module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Weak log canonical models of `ℝ`-linearly equivalent pairs

Let `π : X ⟶ U` be a projective morphism from a normal quasi-projective variety `X`, and let
`(X, Δ)` and `(X, Δ')` be log canonical pairs with `K_X + Δ' ∼_{ℝ,U} μ (K_X + Δ)` for a real
number `μ > 0`. Let `π_Y : Y ⟶ U` be a morphism. Then a rational map `φ : X ⤏ Y` is a weak log
canonical model of `K_X + Δ` over `U` if and only if it is a weak log canonical model of `K_X + Δ'`
over `U`.

## Main results

* `RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver`: `φ` is a weak log canonical
  model of `K_X + Δ` over `U` if and only if it is one of `K_X + Δ'`.

## Implementation notes

The varieties are schemes over an arbitrary field `k` rather than over `ℂ`. Being a weak log
canonical model of either divisor includes that `φ` is a birational contraction over `U`, that `π`
and `π_Y` are projective, and that `Y` is a normal quasi-projective variety, so these conditions
are not assumed separately; the normality of `Y` is the instance `IsNormal Y`. No hypothesis is
placed on `U`. In particular `U` need not be separated: for a common resolution `p : W ⟶ X`,
`q : W ⟶ Y` of `φ` the two morphisms `π ∘ p` and `π_Y ∘ q` from `W` to `U` agree because they agree
on a dense open subset and both factor through the scheme-theoretic image of `π ∘ p`, which is
separated, being the image of the separated scheme `W` under a surjective proper morphism.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.9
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

/-- The pull-back along a dominant morphism of a divisor which is a difference of `ℝ`-linearly
equivalent divisors exists. -/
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

/-- The inclusion `V' ⟶ B` of a dense open subset `V' ≤ B` has dense range. -/
private theorem denseRange_homOfLE_aux {X : Scheme.{u}} {B V' : X.Opens} (hV' : Dense (V' : Set X))
    (hV'B : V' ≤ B) : DenseRange (X.homOfLE hV'B) := by
  have hr : Set.range (X.homOfLE hV'B) = B.ι ⁻¹' (V' : Set X) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have := congrArg (fun f => f y) (Scheme.homOfLE_ι X hV'B)
      simp only [Scheme.Hom.comp_apply] at this
      show B.ι (X.homOfLE hV'B y) ∈ (V' : Set X)
      rw [this]; exact y.2
    · intro hx
      refine ⟨⟨B.ι x, hx⟩, ?_⟩
      apply B.ι.isEmbedding.injective
      have := congrArg (fun f => f (⟨B.ι x, hx⟩ : V')) (Scheme.homOfLE_ι X hV'B)
      simp only [Scheme.Hom.comp_apply] at this
      exact this
  rw [DenseRange, hr]
  exact hV'.preimage B.ι.isOpenMap

/-- Two morphisms `p ≫ π` and `r` from a reduced scheme `W` agree after precomposition with a
dominant morphism, if they agree along a partial isomorphism `E : A ≅ B` of dense opens between
`W` and `X`, where `p` is `E` on a dense open `V ⊆ A` and `r` is `π` on `E⁻¹` of a dense open
`V' ⊆ B`. -/
private theorem exists_dominant_comp_eq_aux {W X U : Scheme.{u}} [IsReduced W]
    (p : W ⟶ X) (π : X ⟶ U) (r : W ⟶ U) {A : W.Opens} {B : X.Opens}
    (hA : Dense (A : Set W)) (E : A.toScheme ≅ B.toScheme)
    {V : W.Opens} (hV : Dense (V : Set W)) (hVA : V ≤ A)
    {V' : X.Opens} (hV' : Dense (V' : Set X)) (hV'B : V' ≤ B)
    (h1 : W.homOfLE hVA ≫ E.hom ≫ B.ι = V.ι ≫ p)
    (h2 : X.homOfLE hV'B ≫ E.inv ≫ A.ι ≫ r = V'.ι ≫ π) :
    ∃ (T : Scheme.{u}) (g : T ⟶ W), IsDominant g ∧ g ≫ p ≫ π = g ≫ r := by
  let ι0 : V'.toScheme ⟶ W := X.homOfLE hV'B ≫ E.inv ≫ A.ι
  haveI : IsDominant (X.homOfLE hV'B) := ⟨denseRange_homOfLE_aux hV' hV'B⟩
  haveI : IsDominant A.ι := Opens.isDominant_ι hA
  haveI : IsDominant ι0 := inferInstance
  have hT : Dense ((ι0 ⁻¹ᵁ V : V'.toScheme.Opens) : Set V'.toScheme) :=
    hV.preimage ι0.isOpenMap
  let T : V'.toScheme.Opens := ι0 ⁻¹ᵁ V
  haveI : IsDominant T.ι := Opens.isDominant_ι hT
  haveI : IsDominant (T.ι ≫ ι0) := inferInstance
  refine ⟨T.toScheme, T.ι ≫ ι0, inferInstance, ?_⟩
  have hr : Set.range (T.ι ≫ ι0) ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨ι0 x.1, x.2⟩, rfl⟩
  let lift : T.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (T.ι ≫ ι0) hr
  have hlift : lift ≫ V.ι = T.ι ≫ ι0 := IsOpenImmersion.lift_fac _ _ _
  have h3 : lift ≫ W.homOfLE hVA = T.ι ≫ X.homOfLE hV'B ≫ E.inv := by
    rw [← cancel_mono A.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι]
    rw [hlift]
  have h4 : lift ≫ W.homOfLE hVA ≫ E.hom = T.ι ≫ X.homOfLE hV'B := by
    rw [← Category.assoc, h3]; simp
  have h5 : (T.ι ≫ ι0) ≫ p = T.ι ≫ V'.ι := by
    rw [← hlift, Category.assoc, ← h1, reassoc_of% h4]
    simp
  have h6 : ι0 ≫ r = V'.ι ≫ π := by
    simpa [ι0] using h2
  calc (T.ι ≫ ι0) ≫ p ≫ π = T.ι ≫ V'.ι ≫ π := by
        rw [← Category.assoc, h5, Category.assoc]
    _ = (T.ι ≫ ι0) ≫ r := by rw [Category.assoc, h6]

/-- Two morphisms `a, b : W ⟶ U` from a reduced separated scheme `W`, with `a` proper, which agree
after precomposition with a dominant morphism are equal, whatever the scheme `U` is. -/
private theorem eq_of_isProper_of_isDominant_comp_eq_aux {T W U : Scheme.{u}} [IsReduced W]
    [W.IsSeparated] (a b : W ⟶ U) [IsProper a] (g : T ⟶ W) [IsDominant g]
    (h : g ≫ a = g ≫ b) : a = b := by
  haveI : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  haveI : IsSchemeTheoreticallyDominant (𝟙 W) := IsSchemeTheoreticallyDominant.of_isDominant _
  have hk : ∀ c : W ⟶ U, (g ≫ c).ker = c.ker := fun c => by
    have h1 := Scheme.Hom.ker_comp g c
    have h2 := Scheme.Hom.ker_comp (𝟙 W) c
    rw [Category.id_comp] at h2
    rw [h1, h2, IsSchemeTheoreticallyDominant.ker_eq_bot, IsSchemeTheoreticallyDominant.ker_eq_bot]
  have hker : a.ker = b.ker := by rw [← hk a, ← hk b, h]
  let ι : a.image ⟶ U := a.imageι
  have hι : ι.ker = a.ker := Scheme.IdealSheafData.ker_subschemeι _
  let b' : W ⟶ a.image := IsClosedImmersion.lift ι b (by rw [hι, hker])
  have hb' : b' ≫ ι = b := IsClosedImmersion.lift_fac ι b _
  let a' : W ⟶ a.image := a.toImage
  have ha' : a' ≫ ι = a := a.toImage_imageι
  haveI : UniversallyClosed (a' ≫ ι) := by rw [ha']; infer_instance
  haveI : UniversallyClosed a' := UniversallyClosed.of_comp_of_isSeparated a' ι
  haveI : QuasiCompact a := inferInstance
  have hrange : Set.range a' = Set.univ := by
    have h1 : (a.ker.support : Set U) = closure (Set.range a) := Scheme.Hom.support_ker a
    have h2 : IsClosed (Set.range a) := a.isClosedMap.isClosed_range
    rw [h2.closure_eq] at h1
    have h3 : Set.range ι = Set.range a := by
      rw [show Set.range ι = (a.ker.support : Set U) from Scheme.IdealSheafData.range_subschemeι _,
        h1]
    ext z
    simp only [Set.mem_univ, iff_true]
    have : ι z ∈ Set.range a := h3 ▸ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_⟩
    apply ι.isEmbedding.injective
    have e : ι (a' w) = a w := by rw [← Scheme.Hom.comp_apply, ha']
    rw [e, hw]
  haveI : Surjective a' := ⟨Set.range_eq_univ.mp hrange⟩
  haveI : (a.image).IsSeparated := Scheme.isSeparated_of_surjective_universallyClosed a'
  have : a' = b' := by
    refine ext_of_isDominant g ?_
    rw [← cancel_mono ι]
    simp only [Category.assoc, ha', hb', h]
  rw [← ha', this, hb']

/-- If `(W, p, q)` is a common resolution of a rational map `φ : X ⤏ Y` over `U` (via `π` and
`πY`), with `π` proper, then `π ∘ p = π_Y ∘ q`; no hypothesis on `U` is needed. -/
private theorem comp_eq_comp_of_isProper_aux {k : Type u} [Field k] {X Y W U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y} [IsProper π] [IsProper p]
    (hW : IsCommonResolution sX sY φ p q) (hφ : Flips.RationalMap.IsOver π πY φ) :
    p ≫ π = q ≫ πY := by
  have hWi := hW.isNormalVariety.1
  haveI : IsIntegral W := hWi.toIsIntegral
  haveI : IsSeparated (p ≫ sX) := hWi.toIsSeparated
  haveI : W.IsSeparated := ⟨by
    rw [show Limits.terminal.from W = (p ≫ sX) ≫ Limits.terminal.from _ from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  obtain ⟨h, ⟨e, he, he'⟩, hq⟩ := hW.exists_isInverse_compHom
  have h1 : e.toPartialMap.equiv p.toPartialMap := Scheme.PartialMap.toRationalMap_eq_iff.mp he
  have h2 : ((e.symm.toPartialMap.compHom q).compHom πY).equiv π.toPartialMap := by
    refine Scheme.PartialMap.toRationalMap_eq_iff.mp ?_
    rw [Scheme.RationalMap.compHom_toRationalMap, Scheme.RationalMap.compHom_toRationalMap]
    show (e.symm.toRationalMap.compHom q).compHom πY = π.toRationalMap
    rw [he', hq]; exact hφ
  obtain ⟨V, hV, hVA, hVA', hV1⟩ := h1
  obtain ⟨V', hV', hV'B, hV'B', hV'1⟩ := h2
  simp [Scheme.PartialMap.restrict] at hV1 hV'1
  obtain ⟨T, g, hg, hgeq⟩ := exists_dominant_comp_eq_aux p π (q ≫ πY) (A := e.source)
    (B := e.target) e.dense_source e.iso hV hVA hV' hV'B
    (by
      have k1 : W.homOfLE (show V ≤ ⊤ from hVA') ≫ (⊤ : W.Opens).ι = V.ι :=
        Scheme.homOfLE_ι W _
      exact hV1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) k1)))
    (by
      have k1 : X.homOfLE (show V' ≤ ⊤ from hV'B') ≫ (⊤ : X.Opens).ι = V'.ι :=
        Scheme.homOfLE_ι X _
      have h3 : X.homOfLE hV'B ≫ ((e.iso.inv ≫ e.symm.target.ι) ≫ q) ≫ πY = V'.ι ≫ π :=
        hV'1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) k1))
      calc X.homOfLE hV'B ≫ e.iso.inv ≫ e.source.ι ≫ q ≫ πY
          = X.homOfLE hV'B ≫ ((e.iso.inv ≫ e.symm.target.ι) ≫ q) ≫ πY := by
            simp only [Category.assoc]; rfl
        _ = V'.ι ≫ π := h3)
  haveI := hg
  haveI : IsProper (p ≫ π) := inferInstance
  exact eq_of_isProper_of_isDominant_comp_eq_aux (p ≫ π) (q ≫ πY) g hgeq

end Aux

/-- If `φ` is a weak log canonical model of `K + Δ` over `U`, `(X, Δ')` is log canonical, and
`K + Δ' ∼_{ℝ,U} μ (K + Δ)` with `μ > 0`, then `φ` is a weak log canonical model of `K + Δ'` over
`U`, provided that `p ≫ π = q ≫ πY` for every common resolution `(W, p, q)` of `φ`. -/
private theorem transfer_aux {k : Type u} [Field k]
    {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ Δ' : RDivisor X} {φ : X.RationalMap Y} {μ : ℝ}
    (hX : Mori.IsNormalVariety k sX) (h : IsWeakLogCanonicalModel sX sY π πY n K Δ φ)
    (hΔ' : IsLogCanonical sX n K Δ') (hμ : 0 < μ)
    (hM : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + Δ')
      (μ • (Divisor.toRDivisor K + Δ)))
    (hπ : ∀ {W : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}, IsCommonResolution sX sY φ p q →
      p ≫ π = q ≫ πY) :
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
  have hπpq : p ≫ π = q ≫ πY := hπ hpq
  set A : RDivisor X := Divisor.toRDivisor K + Δ
  set A' : RDivisor X := Divisor.toRDivisor K + Δ'
  set M : RDivisor X := A' - μ • A with hMdef
  have hM0 : RDivisor.RLinearlyEquivalentOver π M 0 := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hM
    exact ⟨k₀, l, r, φ', s, L, hL, by rw [sub_zero]; exact e⟩
  obtain ⟨pM, hpM⟩ := exists_isRCartierPullback_aux (π := π) p hM
  have e : μ • A + (1 : ℝ) • M = A' := by
    rw [one_smul, hMdef]
    abel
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

/-- **Weak log canonical models of `ℝ`-linearly equivalent pairs.** Let `X` be a normal
quasi-projective variety, `(X, Δ)` and `(X, Δ')` log canonical pairs with canonical divisor `K`,
and `μ > 0` with `K + Δ' ∼_{ℝ,U} μ (K + Δ)` along `π : X ⟶ U`. Then `φ : X ⤏ Y` is a weak log
canonical model of `K + Δ` over `U` if and only if it is a weak log canonical model of `K + Δ'`
over `U`. -/
@[mmp "lem_bcv_equiv_models_i"]
public theorem isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver {k : Type u} [Field k]
    {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] (hXq : Mori.IsQuasiProjectiveVariety k sX)
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ Δ' : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ' : IsLogCanonical sX n K Δ') {μ : ℝ} (hμ : 0 < μ)
    (h : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + Δ')
      (μ • (Divisor.toRDivisor K + Δ)))
    (φ : X.RationalMap Y) :
    IsWeakLogCanonicalModel sX sY π πY n K Δ φ ↔ IsWeakLogCanonicalModel sX sY π πY n K Δ' φ := by
  have hX : Mori.IsNormalVariety k sX := ⟨hXq.toIsVariety, inferInstance⟩
  have hπ : ∀ {A : RDivisor X}, IsWeakLogCanonicalModel sX sY π πY n K A φ →
      ∀ {W : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}, IsCommonResolution sX sY φ p q →
        p ≫ π = q ≫ πY := fun {A} hA {W} {p} {q} hpq => by
    have hφ := hA.isNonPositive.isBirationalContractionOver
    haveI : IsProper π := hφ.isGrothendieckProjective.isProper
    haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
    exact comp_eq_comp_of_isProper_aux hpq hφ.isOver
  refine ⟨fun hm => transfer_aux hX hm hΔ' hμ h (hπ hm), fun hm => ?_⟩
  have hμ' : 0 < μ⁻¹ := inv_pos.mpr hμ
  have h' : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + Δ)
      (μ⁻¹ • (Divisor.toRDivisor K + Δ')) := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := h
    refine ⟨k₀, l, (-μ⁻¹) • r, φ', (-μ⁻¹) • s, L, hL, ?_⟩
    have key : (Divisor.toRDivisor K + Δ) - μ⁻¹ • (Divisor.toRDivisor K + Δ') =
        (-μ⁻¹) • ((Divisor.toRDivisor K + Δ') - μ • (Divisor.toRDivisor K + Δ)) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ.ne']
      simp only [neg_smul, one_smul]
      abel
    rw [key, e, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_smul, smul_eq_mul]
  exact transfer_aux hX hm hΔ hμ' h' (hπ hm)

end MMP.BCHM.RationalMap
