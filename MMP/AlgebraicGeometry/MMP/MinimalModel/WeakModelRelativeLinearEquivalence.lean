module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Weak log canonical models and relative `ℝ`-linear equivalence

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` with canonical divisor `K_X`,
`φ : X ⤏ Y` a birational contraction over `U`, `(X, Δ)` and `(X, Δ')` log canonical pairs and
`μ > 0` a real number with `K_X + Δ' ∼_{ℝ,U} μ (K_X + Δ)`. If `φ` is a weak log canonical model of
`K_X + Δ` over `U`, then it is a weak log canonical model of `K_X + Δ'` over `U`.

Writing `M = (K_X + Δ') - μ (K_X + Δ) ∼_{ℝ,U} 0`, its push-forward `φ_* M` is `∼_{ℝ,U} 0`, hence
numerically trivial over `U`, so `φ_* (K_X + Δ') = μ φ_* (K_X + Δ) + φ_* M` is nef over `U`.
Let `(W, p, q)` be a common resolution of `φ` and `E = p^* (K_X + Δ) - q^* φ_* (K_X + Δ)`,
`E' = p^* (K_X + Δ') - q^* φ_* (K_X + Δ')`. The divisor `E' - μ E = p^* M - q^* φ_* M` is
numerically `q`-trivial with `q_* (E' - μ E) = 0`, so `E' = μ E` by
`Flips.IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero`, and `φ` is
`(K_X + Δ')`-non-positive.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.of_rLinearlyEquivalentOver`: a weak log canonical model
  of `K_X + Δ` over `U` is one of `K_X + Δ'` when `K_X + Δ' ∼_{ℝ,U} μ (K_X + Δ)` with `μ > 0` and
  `(X, Δ')` log canonical.

## Implementation notes

`X` and `Y` are varieties over an arbitrary field `k`, whereas Birkar, Cascini, Hacon and McKernan
take `X`, `Y` and `U` to be complex quasi-projective varieties. The hypothesis
`BCHM.RationalMap.IsWeakLogCanonicalModel` includes that `π` and `πY : Y ⟶ U` are projective,
that `φ` is a birational contraction over `U` and that `Y` is a normal quasi-projective variety. Of
`X` it is only assumed that it is a normal variety, and of `U` only that it is separated, so that
`p ≫ π = q ≫ πY` for every common resolution `(W, p, q)` of `φ`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468, Lemma 3.6.9
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- Every proper curve has a normalization, of dimension at most one. -/
private theorem exists_curveNormalization_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (C : ProperCurve sX) :
    ∃ (N : Scheme.{u}) (ν : N ⟶ C.scheme) (_ : IsCurveNormalization ν),
      topologicalKrullDim N ≤ 1 := by
  let p := C.ι ≫ sX
  have : AlgebraicGeometry.IsCurve k p := C.isCurve
  have hX := finite_irreducibleComponents_of_locallyOfFiniteType k p
  have hvar : AlgebraicGeometry.IsVariety k (normalizationOverField k p ≫ p) :=
    isVariety_normalizationOverField k p
  have : IsIntegral (normalizationSchemeOverField k p) := hvar.toIsIntegral
  have : IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  have hν : IsCurveNormalization (normalizationOverField k p) :=
    { isIntegral := inferInstance
      isNormal := Scheme.isNormal_normalizationScheme C.scheme hX
      isFinite := inferInstance
      isBirationalMorphism := by
        have : Finite (irreducibleComponents (normalizationSchemeOverField k p)) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        have : Finite (irreducibleComponents C.scheme) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational
          (normalizationOverField k p) (Scheme.isBirational_normalization C.scheme hX)
          (Or.inl ⟨inferInstance, inferInstance⟩)
        exact isBirationalMorphism_of_isIso_resLE _ U V hU.nonempty hV.nonempty hUV hiso }
  exact ⟨_, _, hν, (topologicalKrullDim_normalizationSchemeOverField k p).le.trans C.dim_le⟩

/-- Every presentation of an `ℝ`-divisor by Cartier divisors has an intersection number with a
proper curve. -/
private theorem exists_isRIntersectionNumber_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) : ∃ x : ℝ, IsRIntersectionNumber k sX D r L C x := by
  obtain ⟨N, ν, hν, hdim⟩ := exists_curveNormalization_aux C
  have := hν.isFinite
  haveI : IsProper ((ν ≫ C.ι) ≫ sX) := by rw [Category.assoc]; infer_instance
  exact ⟨∑ j, r j * ((L j).degreeOn k sX (ν ≫ C.ι) hdim (hL j) : ℝ), hL,
    fun j => (L j).degreeOn k sX (ν ≫ C.ι) hdim (hL j), hD,
    fun j => ⟨N, ν, hν, hdim, rfl⟩, rfl⟩

/-- Adding a numerically `f`-trivial divisor to a nonnegative multiple of an `f`-nef divisor gives
an `f`-nef divisor. -/
private theorem isRelativelyNef_smul_add_aux {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {f : X ⟶ Y} {A N : RDivisor X} {μ : ℝ} (hμ : 0 ≤ μ) (hA : IsRelativelyNef k sX f A)
    (hN : IsNumericallyTrivialOver k sX f N) : IsRelativelyNef k sX f (μ • A + N) := by
  obtain ⟨m, r, L, hL, hAeq, hnef⟩ := hA
  obtain ⟨⟨mN, rN, LN, hLN, hNeq⟩, -, hNn⟩ := hN
  have hNeq' : N = ∑ j, rN j • Divisor.toRDivisor (LN j) := by
    simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hNeq
  have hLL : ∀ j, (Fin.append L LN j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append L LN j).IsCartier)
      (fun i => by simpa using hL i) (fun i => by simpa using hLN i) j
  have hD : μ • A + N =
      ∑ j, Fin.append (μ • r) rN j • Divisor.toRDivisor (Fin.append L LN j) := by
    rw [hAeq, hNeq', Fin.sum_univ_add]
    simp [Finset.smul_sum, smul_smul]
  refine ⟨m + mN, Fin.append (μ • r) rN, Fin.append L LN, hLL, hD, fun C hC x hx => ?_⟩
  obtain ⟨xA, hxA⟩ := exists_isRIntersectionNumber_aux A r L hL hAeq C
  obtain ⟨xN, hxN⟩ := exists_isRIntersectionNumber_aux N rN LN hLN hNeq' C
  have h0 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hxN0 : xN = 0 := hNn C hC mN rN LN xN 0 Fin.elim0 Fin.elim0 0 hxN h0
  have hlin := (IsRIntersectionNumber.eq_and_linear k sX C).2 A N r L rN LN xA xN μ 1 hxA hxN
  simp only [one_smul] at hlin
  have := (IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ x _ hx hlin
  rw [this, hxN0]
  have := hnef C hC xA hxA
  nlinarith

/-- A divisor numerically trivial over `Y ⟶ Z` is numerically trivial over `Y`. -/
private theorem isNumericallyTrivialOver_of_comp_aux {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (f : X ⟶ Y) (g : Y ⟶ Z) {N : RDivisor X} (h : IsNumericallyTrivialOver k sX (f ≫ g) N) :
    IsNumericallyTrivialOver k sX f N := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun C hC => h3 C (fun x hx => by simp [hC x hx])⟩

/-- A difference of two divisors `ℝ`-linearly equivalent to zero is `ℝ`-linearly equivalent to
zero. -/
private theorem rLinearlyEquivalentOver_sub_zero_aux {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D₁ D₂ : RDivisor X}
    (h₁ : RDivisor.RLinearlyEquivalentOver π D₁ 0) (h₂ : RDivisor.RLinearlyEquivalentOver π D₂ 0) :
    RDivisor.RLinearlyEquivalentOver π (D₁ - D₂) 0 := by
  obtain ⟨k₁, l₁, r₁, φ₁, s₁, L₁, hL₁, e₁⟩ := h₁
  obtain ⟨k₂, l₂, r₂, φ₂, s₂, L₂, hL₂, e₂⟩ := h₂
  refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ (-r₂), Fin.append φ₁ φ₂, Fin.append s₁ (-s₂),
    Fin.append L₁ L₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => (Fin.append L₁ L₂ j).IsCartier ∧
      ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty ((Fin.append L₁ L₂ j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩))
      (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i) j
  · rw [sub_zero] at e₁ e₂ ⊢
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [e₁, e₂]
    abel

/-- If `D` and `D'` are `ℝ`-linearly equivalent over `U`, then `D - D'` has an `ℝ`-Cartier
pull-back along a dominant morphism `f : T ⟶ X`. -/
private theorem exists_isRCartierPullback_aux {X T U : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral T] [CompactSpace T] [IsLocallyNoetherian T]
    [IsNormal T] {π : X ⟶ U} (f : T ⟶ X) [IsDominant f] {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') :
    ∃ G : RDivisor T, IsRCartierPullback f (D - D') G := by
  obtain ⟨k₀, l, r, φ, s, L, hL, e⟩ := h
  have hgen : ∀ j, ∀ Z : irreducibleComponents T,
      f (componentGenericPoint T Z) ∉ (L j).supp := fun j =>
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _
  have hpb : IsRCartierPullback f (∑ j, s j • Divisor.toRDivisor (L j))
      (∑ j, s j • Divisor.toRDivisor ((L j).pullback (hL j).1 (hgen j))) :=
    MMP.Fourfold.isRCartierPullback_sum _ _ _ fun j _ =>
      MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
        (hL j).1 (hgen j) (Divisor.isPullback_pullback (hL j).1 (hgen j)))
  rw [e, add_comm]
  exact ⟨_, MMP.Fourfold.isRCartierPullback_add_sum_principal f hpb r φ⟩

/-- The birational transform is `ℝ`-linear. -/
private theorem transformDivisor_smul_add_smul_aux {X Y : Scheme.{u}} (φ : X.RationalMap Y)
    (a b : ℝ) (D₁ D₂ : RDivisor X) :
    Mori.RationalMap.transformDivisor φ (a • D₁ + b • D₂) =
      a • Mori.RationalMap.transformDivisor φ D₁ + b • Mori.RationalMap.transformDivisor φ D₂ := by
  simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_smul]

end Aux

/-- **Weak log canonical models under `ℝ`-linear equivalence.** Let `φ : X ⤏ Y` be a weak log
canonical model of `K_X + Δ` over `U`, `(X, Δ')` a log canonical pair and `μ > 0` with
`K_X + Δ' ∼_{ℝ,U} μ (K_X + Δ)`. Then `φ` is a weak log canonical model of `K_X + Δ'` over `U`. -/
@[mmp "lem_bcv_model_weak_transfer"]
public theorem IsWeakLogCanonicalModel.of_rLinearlyEquivalentOver {k : Type u} [Field k]
    {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ Δ' : RDivisor X} {φ : X.RationalMap Y} {μ : ℝ}
    (hX : Mori.IsNormalVariety k sX) (h : IsWeakLogCanonicalModel sX sY π πY n K Δ φ)
    (hΔ' : IsLogCanonical sX n K Δ') (hμ : 0 < μ)
    (hM : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + Δ')
      (μ • (Divisor.toRDivisor K + Δ))) :
    IsWeakLogCanonicalModel sX sY π πY n K Δ' φ := by
  classical
  have hφ := h.isNonPositive.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWn, hWnorm, pD, qD, hpD, hqD, hE, hexc⟩ :=
    h.isNonPositive.exists_commonResolution
  haveI := hWn
  haveI := hWnorm
  have hY : IsNormalVariety k sY := ⟨h.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hqY]; exact hW
  have hπpq : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hφ.isOver
  set A : RDivisor X := Divisor.toRDivisor K + Δ with hAdef
  set A' : RDivisor X := Divisor.toRDivisor K + Δ' with hA'def
  set M : RDivisor X := A' - μ • A with hMdef
  have hM0 : RDivisor.RLinearlyEquivalentOver π M 0 := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hM
    exact ⟨k₀, l, r, φ', s, L, hL, by rw [sub_zero]; exact e⟩
  obtain ⟨pM, hpM⟩ := exists_isRCartierPullback_aux (π := π) p hM
  have e : μ • A + (1 : ℝ) • M = A' := by rw [one_smul, hMdef]; abel
  have hpA' : IsRCartierPullback p A' (μ • pD + (1 : ℝ) • pM) := by
    have := IsRCartierPullback.smul_add_smul hpD hpM μ 1
    rwa [e] at this
  have hpush : Mori.RationalMap.transformDivisor φ A' =
      μ • Mori.RationalMap.transformDivisor φ A +
        (1 : ℝ) • Mori.RationalMap.transformDivisor φ M := by
    rw [← transformDivisor_smul_add_smul_aux, e]
  have hpM0 : RDivisor.RLinearlyEquivalentOver (p ≫ π) pM 0 :=
    RDivisor.RLinearlyEquivalentOver.pullback hM0 hpM (MMP.Fourfold.isRCartierPullback_zero p)
  have hpM0' : RDivisor.RLinearlyEquivalentOver (q ≫ πY) pM 0 := by rw [← hπpq]; exact hpM0
  have hqpM0 : RDivisor.RLinearlyEquivalentOver πY
      (Mori.RationalMap.transformDivisor q.toRationalMap pM) 0 := by
    have := RDivisor.RLinearlyEquivalentOver.transformDivisor hY hW'
      hpq.isBirationalMorphism_snd hpM0'
    rwa [map_zero] at this
  have hGM : Mori.RationalMap.transformDivisor q.toRationalMap pM =
      Mori.RationalMap.transformDivisor φ M :=
    IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq hpM
  rw [hGM] at hqpM0
  have hnefM : IsNumericallyTrivialOver k sY πY (Mori.RationalMap.transformDivisor φ M) := by
    have := hqpM0.isWeilNumericallyEquivalentOver (k := k) (sX := sY)
    simpa only [IsWeilNumericallyEquivalentOver, sub_zero] using this
  obtain ⟨qM, hqM⟩ := exists_isRCartierPullback_aux (π := πY) q hqpM0
  rw [sub_zero] at hqM
  have hqA' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ A')
      (μ • qD + (1 : ℝ) • qM) := by
    rw [hpush]
    exact IsRCartierPullback.smul_add_smul hqD hqM μ 1
  have hqM0' : RDivisor.RLinearlyEquivalentOver (q ≫ πY) qM 0 :=
    RDivisor.RLinearlyEquivalentOver.pullback hqpM0 hqM (MMP.Fourfold.isRCartierPullback_zero q)
  have hnt := (rLinearlyEquivalentOver_sub_zero_aux hpM0' hqM0').isWeilNumericallyEquivalentOver
    (k := k) (sX := p ≫ sX)
  simp only [IsWeilNumericallyEquivalentOver, sub_zero] at hnt
  have hnt' := isNumericallyTrivialOver_of_comp_aux q πY hnt
  have hpush0 : Mori.RationalMap.transformDivisor q.toRationalMap (pM - qM) = 0 := by
    rw [map_sub, hGM, MMP.Flips.transformDivisor_of_isRCartierPullback hY hW'
      hpq.isBirationalMorphism_snd hqM, sub_self]
  have hz : pM - qM = 0 :=
    IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero hY hW hqY
      hpq.isBirationalMorphism_snd hnt' hpush0
  have hpqM : pM = qM := sub_eq_zero.mp hz
  have hEeq : (μ • pD + (1 : ℝ) • pM) - (μ • qD + (1 : ℝ) • qM) = μ • (pD - qD) := by
    rw [hpqM, smul_sub]; abel
  refine ⟨hΔ', h.isQuasiProjectiveVariety_target,
    ⟨hφ, W, p, q, hpq, hWn, hWnorm, μ • pD + (1 : ℝ) • pM, μ • qD + (1 : ℝ) • qM, hpA', hqA',
      ?_, ?_⟩, ?_⟩
  · rw [hEeq]; exact smul_nonneg hμ.le hE
  · intro G hG
    rw [hEeq] at hG
    refine hexc G fun h0 => hG ?_
    simp [h0]
  · have hnefA := h.isRelativelyNef
    rw [hpush]
    simpa only [one_smul] using
      isRelativelyNef_smul_add_aux (sX := sY) hμ.le hnefA hnefM

end MMP.BCHM.RationalMap
