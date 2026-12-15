module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegreeAgree
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Resolution.OrderReduction.EmptyEntriesInert

/-!
# Pull-backs of a numerically trivial divisor to a common resolution

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, `φ : X ⤏ Y` a
birational contraction over `U` and `(W, p, q)` a common resolution of `φ`. Let `N` be an
`ℝ`-Cartier divisor on `X` with `N ≡_U 0` whose push-forward `φ_* N` is `ℝ`-Cartier. Then the two
pull-backs to `W` agree: `p^* N = q^* (φ_* N)`.

Indeed `K = p^* N - q^* (φ_* N)` is numerically `q`-trivial: a curve `C ⊆ W` contracted by `q`
meets `q^* (φ_* N)` trivially, and either `p` contracts it too or `p(C)` is a curve contracted by
`π` (as `p ≫ π = q ≫ π_Y`), so `p^* N · C = d (N · p(C)) = 0` by the projection formula. Moreover
`q_* K = φ_* N - φ_* N = 0`, and a numerically `q`-trivial divisor with vanishing push-forward is
zero.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial`:
  `p^* N = q^* (φ_* N)`.

## Implementation notes

The pull-backs `p^* N` and `q^* (φ_* N)` are `ℝ`-divisors `N_p` and `N_q` on `W` given with the
witnesses `Flips.IsRCartierPullback p N N_p` and `Flips.IsRCartierPullback q (φ_* N) N_q`; the
second one carries the hypothesis that `φ_* N` is `ℝ`-Cartier. The condition `N ≡_U 0` is
`Flips.IsWeilNumericallyEquivalentOver`, which contains the `ℝ`-Cartier hypothesis on `N`.

[BCHM] works over `ℂ` with `X`, `Y` and `U` normal quasi-projective varieties. The argument holds
over any field and uses only the quasi-projectivity of `X` (through the projection formula for
curves on `W`, which is projective over `X`) and the separatedness of `U` (to have
`p ≫ π = q ≫ π_Y`); these are the only hypotheses kept on `X` and `U` beyond normality of `X`, and
`Y` is only asked to be a normal variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- A Cartier divisor with a pull-back has a Cartier pull-back. -/
private theorem isCartier_of_isPullback {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S] [CompactSpace X] [IsIntegral S]
    {g : S ⟶ X} {B : Divisor X} (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') : B'.IsCartier := by
  rw [← h.pullback_eq hBc]
  exact hBc.isCartier_pullback g hB

/-- The intersection number of an invertible sheaf with a projective curve is its degree
along the curve. -/
private theorem lineBundleCurveIntersection_eq_degreeOn' {k : Type u} [Field k] {S : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} [QuasiCompact sS] (L : S.Modules)
    [hL : Stacks.Ample.IsInvertibleModule S L] (C : ProperCurve sS)
    (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    MMP.Resolution.lineBundleCurveIntersection L C = MMP.Mori.degreeOn k sS C.ι C.dim_le L := by
  have : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L := hL
  have hcurve : AlgebraicGeometry.IsCurve k (C.ι ≫ sS) :=
    { toIsIntegral := inferInstance
      toIsSeparated := inferInstance
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstance
      topologicalKrullDim_eq_one := C.dim_eq }
  have : AlgebraicGeometry.IsProjectiveVariety k (C.ι ≫ sS) :=
    { toIsVariety := hcurve.toIsVariety
      isProjective := hC }
  have : Stacks.Ample.IsInvertibleModule C.scheme
      ((Scheme.Modules.pullback C.ι).obj L) :=
    MMP.Mori.isInvertible_pullback_obj C.ι _
  unfold MMP.Resolution.lineBundleCurveIntersection
  rw [MMP.Resolution.degree_eq_invertibleCurveDegree (C.ι ≫ sS) _ C.dim_le,
    ← MMP.Mori.degreeOn_eq_invertibleCurveDegree]

/-- **Degree of a pulled-back Cartier divisor on a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `B` a Cartier divisor on `X` with pull-back `B'`, and `C ⊆ S` a projective curve. If `C`
is contracted by `g` then `(B' · C) = 0`; otherwise `(B' · C) = r (B · Γ)` for the projective curve
`Γ = g(C)`, where `r` is the residue field degree, independent of `B`. -/
private theorem degreeOn_pullback' {k : Type u} [Field k] {S X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sS : S ⟶ Spec (.of k)) (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS]
    [IsNormal S] [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S]
    (B : Divisor X) (hBc : B.IsCartier)
    (hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp)
    (B' : Divisor S) (hB' : B.IsPullback g hB B') (hB'c : B'.IsCartier)
    (C : ProperCurve sS) (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    (C.IsContractedBy g → B'.degreeOn k sS C.ι C.dim_le hB'c = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        IsProjectiveMorphism (Γ.ι ≫ sX) ∧
        B'.degreeOn k sS C.ι C.dim_le hB'c =
          (residueFieldDegree g C.point : ℤ) * B.degreeOn k sX Γ.ι Γ.dim_le hBc) := by
  subst hs
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact (g ≫ sX) := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have hinv := hBc.isInvertibleModule_divisorialSheaf
  have hinv' := hB'c.isInvertibleModule_divisorialSheaf
  have e := hB'.divisorialSheafIso (hBc := hBc)
  have hdeg : B'.degreeOn k (g ≫ sX) C.ι C.dim_le hB'c =
      MMP.Resolution.lineBundleCurveIntersection
        ((Scheme.Modules.pullback g).obj B.divisorialSheaf) C := by
    have : Stacks.Ample.IsInvertibleModule S ((Scheme.Modules.pullback g).obj B.divisorialSheaf) :=
      MMP.Mori.isInvertible_pullback_obj g _
    rw [lineBundleCurveIntersection_eq_degreeOn' _ C hC]
    unfold Divisor.degreeOn
    exact MMP.Mori.degreeOn_eq_of_iso k (g ≫ sX) C.ι C.dim_le e
  obtain ⟨h1, h2⟩ := MMP.Resolution.lineBundleCurveIntersection_pullback (sX' := g ≫ sX) g rfl
    B.divisorialSheaf C hC
  refine ⟨fun hc => hdeg.trans (h1 hc), fun hnc hqp => ?_⟩
  obtain ⟨hΓ, hcl, hΓp, -, hval⟩ := h2 hnc hqp
  refine ⟨⟨g C.point, hΓ⟩, rfl, hcl, hΓp, ?_⟩
  rw [hdeg, hval,
    lineBundleCurveIntersection_eq_degreeOn' _ (⟨g C.point, hΓ⟩ : ProperCurve sX) hΓp]
  rfl

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * (((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn k sX C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- **Intersection numbers of a pull-back with a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `G` a pull-back of `D` and `C ⊆ S` a proper curve. If `C` is contracted by `g`, every
intersection number `G · C` vanishes. Otherwise, if `X` is quasi-projective, `G · C = e (D · Γ)`
for the curve `Γ = g(C)` and a natural number `e`. -/
private theorem isRIntersectionNumber_pullback {k : Type u} [Field k] {S X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sS : S ⟶ Spec (.of k)} (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS] [IsNormal S]
    [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) (C : ProperCurve sS) :
    (C.IsContractedBy g → ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S) (x : ℝ),
      IsRIntersectionNumber k sS G r L C x → x = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        ∃ (e : ℕ) (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x' : ℝ),
          IsRIntersectionNumber k sX D r L Γ x' ∧
          ∀ (m' : ℕ) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor S) (x : ℝ),
            IsRIntersectionNumber k sS G r' L' C x → x = e * x') := by
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact sS := AlgebraicGeometry.IsVariety.toQuasiCompact
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  choose hB hpull using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => isCartier_of_isPullback (hL j) (hpull j)
  have hC : IsProjectiveMorphism (C.ι ≫ sS) :=
    MMP.isProjectiveMorphism_of_isProper_of_dim_le_one (C.ι ≫ sS) C.dim_le
  have hdp := fun j =>
    degreeOn_pullback' sX sS g hs (L j) (hL j) (hB j) (L' j) (hpull j) (hL'c j) C hC
  have hx₀ := isRIntersectionNumber_of_presentation (sX := sS) G r L' hL'c hG C
  refine ⟨fun hc m' r' L'' x hx => ?_, fun hnc hqp => ?_⟩
  · have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hdp j).1 hc]
    simp
  · have hB0 : ∀ Z : irreducibleComponents S,
        g (componentGenericPoint S Z) ∉ (0 : Divisor X).supp := fun Z => by
      simp only [DivisorWithCoeffs.supp, Finsupp.support_zero, Finset.sup_empty]
      exact fun h => h
    have hp0 := Divisor.isPullback_pullback (f := g) (Divisor.isCartier_zero (X := X)) hB0
    obtain ⟨Γ, hΓpt, hΓcl, -, -⟩ :=
      (degreeOn_pullback' sX sS g hs 0 Divisor.isCartier_zero hB0 _ hp0
        (isCartier_of_isPullback Divisor.isCartier_zero hp0) C hC).2 hnc hqp
    have hdj : ∀ j, (L' j).degreeOn k sS C.ι C.dim_le (hL'c j) =
        (residueFieldDegree g C.point : ℤ) * (L j).degreeOn k sX Γ.ι Γ.dim_le (hL j) :=
      fun j => by
        obtain ⟨Γj, hpt, -, -, hd⟩ := (hdp j).2 hnc hqp
        obtain rfl : Γj = Γ := ProperCurve.ext (hpt.trans hΓpt.symm)
        exact hd
    refine ⟨Γ, hΓpt, hΓcl, residueFieldDegree g C.point, m, r, L, _,
      isRIntersectionNumber_of_presentation (sX := sX) D r L hL hD Γ,
      fun m' r' L'' x hx => ?_⟩
    have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdj j]
    push_cast
    ring

/-- A pull-back of an `ℝ`-Cartier divisor is a real combination of Cartier divisors. -/
private theorem exists_presentation_of_isRCartierPullback {S X : Scheme.{u}}
    [IsLocallyNoetherian S] [IsNormal S] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {g : S ⟶ X} {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S), (∀ j, (L j).IsCartier) ∧
      G = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, L', hL, -, hpb, hG⟩ := h
  choose hB hpull using hpb
  exact ⟨m, r, L', fun j => isCartier_of_isPullback (hL j) (hpull j), hG⟩

end Aux

/-- **Pull-backs of a numerically trivial divisor to a common resolution agree.** Let
`π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms, with `X` a normal quasi-projective variety,
`Y` a normal variety and `U` separated, `φ : X ⤏ Y` a birational contraction over `U` and
`(W, p, q)` a common resolution of `φ`. Let `N` be an `ℝ`-Cartier divisor on `X` with `N ≡_U 0`
such that `φ_* N` is `ℝ`-Cartier. Then `p^* N = q^* (φ_* N)`. -/
@[mmp "lem_bcv_model_numerically_trivial_pullbacks"]
public theorem IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial
    {k : Type u} [Field k] {X Y U W : Scheme.{u}} [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sX]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hXq : Mori.IsQuasiProjectiveVariety k sX)
    (hY : IsNormalVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    {N : RDivisor X} (hN : IsWeilNumericallyEquivalentOver k sX π N 0)
    {Np Nq : RDivisor W} (hNp : IsRCartierPullback p N Np)
    (hNq : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ N) Nq) :
    Np = Nq := by
  classical
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW.1
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hqY]; exact hW
  have hπpq : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hφ.isOver
  have hqp : Stacks.HProjective.IsQuasiProjective sX := hXq.isQuasiProjective
  obtain ⟨m₁, r₁, L₁, hL₁, e₁⟩ := exists_presentation_of_isRCartierPullback hNp
  obtain ⟨m₂, r₂, L₂, hL₂, e₂⟩ := exists_presentation_of_isRCartierPullback hNq
  -- `Np - Nq` is numerically `q`-trivial
  have hnt : IsNumericallyTrivialOver k (p ≫ sX) q (Np - Nq) := by
    have hLL : ∀ j, (Fin.append L₁ L₂ j).IsCartier := fun j =>
      Fin.addCases (motive := fun j => (Fin.append L₁ L₂ j).IsCartier)
        (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i) j
    have hcc : IsCartierCombination (Np - Nq) := by
      refine ⟨m₁ + m₂, Fin.append r₁ (-r₂), Fin.append L₁ L₂, hLL, ?_⟩
      rw [e₁, e₂, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, toRDivisor_eq_mapCoeffs, sub_eq_add_neg]
    refine ⟨hcc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
      fun C hC m₁' r₁' L₁' x₁ m₂' r₂' L₂' x₂ h1 h2 => ?_⟩
    have h0 : IsRIntersectionNumber k (p ≫ sX) (0 : RDivisor W) (Fin.elim0 : Fin 0 → ℝ)
        (Fin.elim0 : Fin 0 → Divisor W) C 0 :=
      ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
    rw [(IsRIntersectionNumber.eq_and_linear k (p ≫ sX) C).1 0 r₂' L₂' Fin.elim0 Fin.elim0 x₂ 0
      h2 h0]
    have hxq := isRIntersectionNumber_of_presentation (sX := p ≫ sX) Nq r₂ L₂ hL₂ e₂ C
    have hxq0 : ∑ j, r₂ j * (((L₂ j).degreeOn k (p ≫ sX) C.ι C.dim_le (hL₂ j) : ℤ) : ℝ) = 0 :=
      (isRIntersectionNumber_pullback q hqY hNq C).1 hC _ _ _ _ hxq
    have hxp := isRIntersectionNumber_of_presentation (sX := p ≫ sX) Np r₁ L₁ hL₁ e₁ C
    have hxp0 : ∑ j, r₁ j * (((L₁ j).degreeOn k (p ≫ sX) C.ι C.dim_le (hL₁ j) : ℤ) : ℝ) = 0 := by
      by_cases hcp : C.IsContractedBy p
      · exact (isRIntersectionNumber_pullback p rfl hNp C).1 hcp _ _ _ _ hxp
      · obtain ⟨Γ, hΓpt, hΓcl, e, m, r, L, x', hx', hxe⟩ :=
          (isRIntersectionNumber_pullback p rfl hNp C).2 hcp hqp
        have hΓc : Γ.IsContractedBy π := by
          intro y hy
          rw [hΓcl] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          have h1 : π (p z) = πY (q z) := by
            rw [← Scheme.Hom.comp_apply, hπpq, Scheme.Hom.comp_apply]
          have h2 : π (p C.point) = πY (q C.point) := by
            rw [← Scheme.Hom.comp_apply, hπpq, Scheme.Hom.comp_apply]
          rw [h1, hΓpt, h2, hC z hz]
        have hN' : IsNumericallyTrivialOver k sX π N := by
          have h : IsNumericallyTrivialOver k sX π (N - 0) := hN
          rwa [sub_zero] at h
        have hx'0 : x' = 0 := hN'.2.2 Γ hΓc m r L x' 0 Fin.elim0 Fin.elim0 0 hx'
          ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
        rw [hxe _ _ _ _ hxp, hx'0, mul_zero]
    have hlin := (IsRIntersectionNumber.eq_and_linear k (p ≫ sX) C).2 Np Nq r₁ L₁ r₂ L₂ _ _ 1 (-1)
      hxp hxq
    have eD : (1 : ℝ) • Np + (-1 : ℝ) • Nq = Np - Nq := by
      rw [one_smul, neg_one_smul, sub_eq_add_neg]
    rw [eD] at hlin
    rw [(IsRIntersectionNumber.eq_and_linear k (p ≫ sX) C).1 _ r₁' L₁' _ _ x₁ _ h1 hlin, hxp0, hxq0]
    ring
  have hpush0 : Mori.RationalMap.transformDivisor q.toRationalMap (Np - Nq) = 0 := by
    rw [map_sub,
      IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq hNp,
      MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hpq.isBirationalMorphism_snd hNq,
      sub_self]
  exact sub_eq_zero.mp
    (IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero hY hW hqY
      hpq.isBirationalMorphism_snd hnt hpush0)

end MMP.BCHM.RationalMap
