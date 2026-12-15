module
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.Singularities.Plt.TestedOnOneResolution
public import MMP.AlgebraicGeometry.Singularities.Plt.WeakLcModelOfPlt
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.MMP.Fourfold.MinimalModel.LowerDimDltModel
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# The image pair of a restriction setting is plt

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `π : X ⟶ U`, `π_Y : Y ⟶ U`,
`S = ⌊Δ⌋`, `T = φ_* S` and `Γ = φ_* Δ`. Then `T` is a prime divisor of `Y`, `(Y, Γ)` is a purely
log terminal log pair with `⌊Γ⌋ = T`, and `T` is normal.

Since `X` is smooth, `Δ` is `ℝ`-Cartier and the identity of `X` is a log resolution of `(X, Δ)`
without exceptional divisors; the coefficients of `Δ - S` are `< 1` because `⌊Δ⌋ = S`. Hence the
log discrepancies of the divisors exceptional over `X` are positive, so `(X, Δ)` is plt, and the
weak log canonical model `φ` of `K_X + Δ` carries this to `(Y, Γ)`.

## Main results

* `BCHM.IsRestrictionSetting.isPurelyLogTerminal_transformDivisor`: in a restriction setting,
  `φ_* S` is a prime divisor `T`, `(Y, φ_* Δ)` is plt, `⌊φ_* Δ⌋ = T` and `T` is normal.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`, as in [BCHM]. The prime divisor `S` is given
together with the equality `DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1`; the prime divisor
`T = φ_* S` is the value of the birational transform `RationalMap.transformPrimeDivisor φ S`, whose
existence is part of the conclusion. The normality of `T` is the normality of its reduced closed
subscheme `T.idealSheaf.subscheme`. The instances on `Y` are those needed to speak of plt pairs on
`Y`; all of them follow from `Y` being a quasi-projective normal variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori

section Aux

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := ($hX).isSeparated))

/-- A prime divisor `Q` of `Z` over the prime divisor `P` of `X` under a proper birational
morphism: the push-forward of `D` has at `P` the coefficient of `D` at `Q`. -/
private theorem coeff_transformDivisor_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    (Mori.RationalMap.transformDivisor f.toRationalMap D) P = D Q := by
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  haveI : IsSeparated f := IsSeparated.of_comp f sX
  haveI : IsDominant f := hf.isDominant
  have hbij := hf.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk (f Q.genericPoint)) := by
    rw [h]; infer_instance
  haveI : IsIso (f.stalkMap Q.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f Q P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' P).1 hE'
  haveI : ValuationRing (X.presheaf.stalk (f E'.genericPoint)) := by
    rw [h']; infer_instance
  haveI : IsIso (f.stalkMap E'.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Positivity.eq_of_isIso_stalkMap f hbij (h.trans h'.symm))

/-- A prime divisor over a prime divisor is not exceptional. -/
private theorem not_isExceptional_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) :
    ¬ MMP.Flips.IsExceptionalPrimeDivisor sX f Q := by
  var_inst hX sX
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hZ
    hf Q, h, P.coheight_genericPoint]
  norm_num

/-- The identity of a smooth variety is a log resolution of a boundary with snc support. -/
private theorem isLogResolution_id {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {Δ : RDivisor X} (hbd : MMP.Flips.IsBoundary Δ)
    (hsm : IsSmoothScheme sX)
    (hsnc : MMP.Flips.IsSNCDivisor sX (MMP.Intersection.reducedDivisor Δ)) :
    MMP.Flips.IsLogResolution sX Δ (𝟙 X) := by
  classical
  have hY1 : IsNormalVariety ℂ (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hX
  have hsm1 : IsSmoothScheme (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hsm
  have hb : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
  refine ⟨⟨hX, hbd⟩, ?_, hsm1, inferInstance, hb, MMP.Intersection.reducedDivisor Δ, ?_, ?_, ?_⟩
  · rw [Category.id_comp]; exact hX.1
  · intro P
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    by_cases h : P ∈ Δ.support <;> simp [h]
  · intro P
    have hs : (MMP.Flips.birationalInverseTransform (𝟙 X) hb Δ).coeff P = Δ.coeff P :=
      MMP.Flips.birationalInverseTransform_apply_of_genericPoint_eq hX (𝟙 X) hY1.1 hb Δ
        (P := P) rfl
    have hne : ¬ MMP.Flips.IsExceptionalPrimeDivisor sX (𝟙 X) P :=
      not_isExceptional_of_map_eq hX hY1 hb (P := P) rfl
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf, hs]
    simp [hne, DivisorWithCoeffs.coeff_apply]
  · rw [Category.id_comp]; exact hsnc

end Aux

/-- **The image pair of a restriction setting is plt.** Let `(π, π_Y, Δ, φ)` be a restriction
setting over `U` and `S = ⌊Δ⌋`. Then `φ_* S` is a prime divisor `T` of `Y`, `(Y, φ_* Δ)` is a
purely log terminal pair, `⌊φ_* Δ⌋ = T`, and `T` is normal. -/
@[mmp "lem_bsl_terminal_negative_plt"]
public theorem isPurelyLogTerminal_transformDivisor
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY n K Δ φ) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) :
    ∃ T : Mori.PrimeDivisor Y, Mori.RationalMap.transformPrimeDivisor φ S = some T ∧
      IsPurelyLogTerminal sY (Mori.RationalMap.transformDivisor φ Δ) ∧
      DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor φ Δ) =
        Finsupp.single T 1 ∧
      IsNormal T.idealSheaf.subscheme := by
  classical
  haveI : PerfectField ℂ := inferInstance
  have hφ := h.isWeakLogCanonicalModel
  obtain ⟨⟨hXn, hbd⟩, hK, hKΔ, -⟩ := id hφ.isLogCanonical
  have hbd' : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1 := hbd
  have hplt : IsPurelyLogTerminal sX Δ := by
    have hsm := h.isLogSmooth.isSmoothScheme
    have hlr := isLogResolution_id hXn hbd hsm h.isLogSmooth.isSNCDivisor
    have hfl : ∀ P : Mori.PrimeDivisor X,
        ⌊Δ.coeff P⌋ = (Finsupp.single S (1 : ℤ) : Divisor X) P := by
      intro P
      have h1 := congrArg (fun D : Divisor X => D.coeff P) hS
      simp only [DivisorWithCoeffs.coeff_roundDown] at h1
      rw [h1, DivisorWithCoeffs.coeff_apply]
    have hΔS : Δ.coeff S = 1 := by
      have h1 := hfl S
      rw [Finsupp.single_eq_same] at h1
      have h2 := (Int.floor_eq_iff.mp h1)
      have := (hbd' S).2
      push_cast at h2
      linarith [h2.1]
    have hΔlt : ∀ P, P ≠ S → Δ.coeff P < 1 := by
      intro P hP
      have h1 := hfl P
      rw [Finsupp.single_apply, if_neg (Ne.symm hP)] at h1
      have h2 := Int.floor_eq_iff.mp h1
      push_cast at h2
      linarith [h2.2]
    obtain ⟨B, hB⟩ : ∃ B : RDivisor X, Finsupp.single S 1 + B = Δ :=
      ⟨Δ - Finsupp.single S 1, add_sub_cancel _ _⟩
    have hBc : ∀ P, Δ.coeff P = (if P = S then 1 else 0) + B.coeff P := by
      intro P
      have := congrArg (fun D : RDivisor X => D.coeff P) hB
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply] at this ⊢
      rw [← this]
      simp [eq_comm]
    have hBS : B.coeff S = 0 := by
      have := hBc S
      rw [if_pos rfl, hΔS] at this
      linarith
    have hB1 : ∀ P, B.coeff P < 1 := by
      intro P
      by_cases hPS : P = S
      · rw [hPS, hBS]; exact one_pos
      · have h1 := hBc P
        rw [if_neg hPS] at h1
        have := hΔlt P hPS
        linarith
    have hB0 : 0 ≤ B := by
      intro P
      change (0 : ℝ) ≤ B.coeff P
      by_cases hPS : P = S
      · rw [hPS, hBS]
      · have h1 := hBc P
        rw [if_neg hPS] at h1
        have := (hbd' P).1
        linarith
    have hKSB : MMP.Flips.IsCartierCombination (Divisor.toRDivisor K + (Finsupp.single S 1 + B)) := by
      rw [hB]; exact hKΔ
    have hlr' : MMP.Flips.IsLogResolution sX (Finsupp.single S 1 + B) (𝟙 X) := by
      rw [hB]; exact hlr
    have hX1 : IsNormalVariety ℂ (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hXn
    have hb1 : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
    have hK' : K.IsCanonicalDivisor (𝟙 X ≫ sX) n := by rw [Category.id_comp]; exact hK
    have hpush : Mori.RationalMap.transformDivisor (Scheme.Hom.toRationalMap (𝟙 X)) K = K :=
      Finsupp.ext fun P =>
        coeff_transformDivisor_of_map_eq hXn hX1 hb1 (P := P) (Q := P) rfl K
    have hpb : MMP.Flips.IsRCartierPullback (𝟙 X) (Divisor.toRDivisor K + (Finsupp.single S 1 + B))
        (Divisor.toRDivisor K + (Finsupp.single S 1 + B)) := by
      obtain ⟨G, hG, -⟩ := MMP.Flips.existsUnique_isRCartierPullback (𝟙 X) hKSB
      have : G = Divisor.toRDivisor K + (Finsupp.single S 1 + B) := Finsupp.ext fun E =>
        MMP.Fourfold.coeff_eq_of_isRCartierPullback E E rfl hG
      rwa [this] at hG
    obtain ⟨c, hc0, hc'⟩ := MMP.Flips.IsLogResolution.exists_pos_le_logDiscrepancy hK hB0 hBS hB1
      hKSB hlr' hK' hpush hpb
      (fun E hE => absurd hE (not_isExceptional_of_map_eq hXn hX1 hb1 (P := E) rfl))
    rw [hB] at hc'
    refine ⟨⟨hXn, fun P => (hbd' P).1, n, K, hK, hKΔ⟩, hbd, ?_⟩
    intro n' K' E hE b hb
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor hK hKΔ hb
    exact lt_of_lt_of_le hc0 (hc' E hE b hb')
  have hne := h.transformDivisor_roundDown_ne_zero
  rw [hS, Mori.RationalMap.transformDivisor_single] at hne
  obtain ⟨T, hT⟩ : ∃ T, Mori.RationalMap.transformPrimeDivisor φ S = some T := by
    rcases hTS : Mori.RationalMap.transformPrimeDivisor φ S with _ | T
    · rw [hTS] at hne
      exact absurd rfl hne
    · exact ⟨T, rfl⟩
  exact ⟨T, hT, RationalMap.IsWeakLogCanonicalModel.isPurelyLogTerminal_transformDivisor
    h.isProjectiveVariety_base h.comp_eq h.comp_eq_target h.isQFactorial_target hplt hS hφ hT⟩

end MMP.BCHM.IsRestrictionSetting
