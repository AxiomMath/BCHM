module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.DivisorDataNeighbourhood
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictedMapContraction
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSettingBounds
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictedMapWeakLcModel
public import MMP.AlgebraicGeometry.MMP.Termination.LiftedBoundaryKlt
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisorPushforward
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSettingPlt
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionExists
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModelsAnyAmple
public import MMP.AlgebraicGeometry.Singularities.Plt.FiniteDifferents
public import MMP.AlgebraicGeometry.Singularities.Plt.DifferentSupport
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SameExceptionalSmall
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMapBirational
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleClosedSubscheme
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelSemiample
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelPushforward
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentAdditive
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
import all MMP.AlgebraicGeometry.MMP.SpecialFiniteness.TerminalSncPerturbation
import all MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelTargetIso
import all MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SameExceptionalSmall
import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy

/-!
# Finiteness of models in lower dimension excludes a bad sequence of models

Suppose that finiteness of models (`BCHM.FinitenessOfModels`) holds in dimension `n - 1`. Let `U`
be a normal projective variety, `π : X ⟶ U` a projective morphism from a smooth variety `X` of
dimension `n`, `T` a prime divisor of `X`, `a > 0` rational and `H` an effective `π`-ample Cartier
divisor not containing `T`, `A = aH`. Let `Δ⁺` be a `ℚ`-divisor with `(X, Δ⁺)` log smooth,
`⌊Δ⁺⌋ = T` and `(T, (Δ⁺ - T)|_T)` terminal, let `β > 0` and let `I` be an infinite set of positive
integers. For `i ∈ I` let `Θ_i` be an `ℝ`-divisor with `Supp (Θ_i - T) = Supp (Δ⁺ - T)`, all
coefficients of `Θ_i - T` at least `β` at its components and `A ≤ Θ_i - T ≤ Δ⁺ - T`, and let
`φ_i : X ⤏ Y_i` be a log canonical model of `K_X + Θ_i` over `U` with `Y_i` `ℚ`-factorial and
`φ_i_* T ≠ 0`, such that the `φ_i`-exceptional prime divisors do not depend on `i`. Then for some
`i < j` in `I` the map `φ_j ∘ φ_i⁻¹` is an isomorphism near `φ_i_* T`.

For each `i ∈ I`, the map `T ⤏ φ_i_* T` induced by `φ_i` is a weak log canonical model of a klt
pair `(T, Ξ_i)` with `(A|_T) ≤ Ξ_i ≤ (Δ⁺ - T)|_T`. Finiteness of models on `T` leaves finitely
many such models up to isomorphism, and the coefficients of the different of `K_{Y_i} + φ_i_* Θ_i`
on `φ_i_* T` and of the restrictions of the components of `φ_i_* Θ_i` take finitely many values.
Hence two indices `i < j` have isomorphic models on `T` with the same coefficients, and a model
together with these coefficients determines `Y_i` near `φ_i_* T`, so `Y_i` and `Y_j` agree there.

## Main results

* `BCHM.FinitenessOfModels.exists_isIsoNear_of_isLogCanonicalModel`: for some `i < j` the map
  `φ_j ∘ φ_i⁻¹` is an isomorphism near `φ_i_* T`.

## Implementation notes

The setting is that of `BCHM.FinitenessOfModels`: varieties over `ℂ` in `Scheme.{0}`, with the
scheme-theoretic properties of `X` quantified as instances, the dimension of `X` its topological
Krull dimension, and every variety lying over `U` (`π ≫ s_U = s_X`, `π_{Y_i} ≫ s_U = s_{Y_i}`).
Smoothness of `X` is part of `BCHM.IsLogSmooth`. The canonical divisor `K` of `X` is the one with
respect to which the `φ_i` are log canonical models.

The prime divisor `T` is regarded as the divisor `Finsupp.single T 1`, and `A = aH` as the
`ℝ`-divisor `a • H`. That `H` does not contain `T` is `coeff_T H = 0`, which for an effective `H`
is equivalent. Supports of divisors are compared as sets of prime divisors with nonzero coefficient
(`Finsupp.support`), and inequalities of divisors are coefficientwise. The restriction
`(Δ⁺ - T)|_T` is formed along the inclusion `T.idealSheaf.subschemeι` of the reduced subscheme of
`T` (`Mori.RDivisor.IsRestriction`); the restriction exists and is unique, and the hypothesis is
that some restriction is a terminal pair. The instances on `T.idealSheaf.subscheme` (in particular
its normality) are those under which restrictions and terminal pairs are formed; they follow from
`T` being a component of the snc divisor `Supp Δ⁺` on the smooth `X`.

`φ_i_* T ≠ 0` is `Mori.RationalMap.transformPrimeDivisor (φ i) T ≠ none`. The map `φ_j ∘ φ_i⁻¹` is
a rational map `χ : Y_i ⤏ Y_j` with `χ ∘ φ_i = φ_j` (`AlgebraicGeometry.Scheme.RationalMap.comp`,
in diagrammatic order); since `φ_i` is birational and `Y_j` separated it is unique. Composition
needs `Y_i` integral and `φ_i` dominant, consequences of `φ_i` being a log canonical model, which
are recorded as instance arguments.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §4, proof of Lemma 4.3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

private theorem coeff_sub_single_self {X : Scheme.{0}} (D : RDivisor X)
    (T : Mori.PrimeDivisor X) :
    (D - Finsupp.single T (1 : ℝ)).coeff T = D.coeff T - 1 := by
  simp [DivisorWithCoeffs.coeff_apply]

private theorem coeff_sub_single_ne {X : Scheme.{0}} (D : RDivisor X)
    {T P : Mori.PrimeDivisor X} (h : P ≠ T) :
    (D - Finsupp.single T (1 : ℝ)).coeff P = D.coeff P := by
  classical
  simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm h]

/-- The coefficients of a divisor whose round-down is a prime divisor. -/
private theorem coeff_of_roundDown_eq_single {X : Scheme.{0}} {D : RDivisor X}
    {T : Mori.PrimeDivisor X} (h : DivisorWithCoeffs.roundDown D = Finsupp.single T 1) :
    1 ≤ D.coeff T ∧ ∀ P, P ≠ T → 0 ≤ D.coeff P ∧ D.coeff P < 1 := by
  classical
  have key : ∀ P, ⌊D.coeff P⌋ =
      DivisorWithCoeffs.coeff (R := ℤ) (X := X) (Finsupp.single T 1) P := fun P => by
    have := congrArg (fun E : Divisor X => E.coeff P) h
    simpa using this
  refine ⟨?_, fun P hP => ?_⟩
  · have h1 := key T
    rw [DivisorWithCoeffs.coeff_single_self] at h1
    have := (Int.floor_eq_iff.mp h1).1
    simpa using this
  · have h1 := key P
    rw [DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hP)] at h1
    have := Int.floor_eq_iff.mp h1
    simpa using this

/-- A divisor with `coeff_T = 1` and all other coefficients in `[0, 1)` has round-down `T`. -/
private theorem roundDown_eq_single_of_coeff {X : Scheme.{0}} {D : RDivisor X}
    {T : Mori.PrimeDivisor X} (h1 : D.coeff T = 1)
    (h2 : ∀ P, P ≠ T → 0 ≤ D.coeff P ∧ D.coeff P < 1) :
    DivisorWithCoeffs.roundDown D = Finsupp.single T 1 := by
  classical
  refine Finsupp.ext fun P => ?_
  change (DivisorWithCoeffs.roundDown D).coeff P =
    DivisorWithCoeffs.coeff (R := ℤ) (X := X) (Finsupp.single T 1) P
  rw [DivisorWithCoeffs.coeff_roundDown]
  by_cases hP : P = T
  · rw [hP, DivisorWithCoeffs.coeff_single_self, h1]
    simp
  · rw [DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hP)]
    obtain ⟨h3, h4⟩ := h2 P hP
    exact Int.floor_eq_zero_iff.mpr ⟨h3, h4⟩

/-- The coefficients of `Θ₀` are determined by the hypotheses on `Θ₀ - T`. -/
private theorem theta_facts {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {T : Mori.PrimeDivisor X} {D Θ0 : RDivisor X} {a : ℝ} (ha : 0 < a) {H : Divisor X}
    (hH₀ : 0 ≤ H) (hHT : H.coeff T = 0) (hD1 : D.coeff T = 1)
    (hDlt : ∀ P, P ≠ T → D.coeff P < 1)
    (hbd : ∀ P, 0 ≤ Θ0.coeff P ∧ Θ0.coeff P ≤ 1)
    (hΘsupp : (Θ0 - Finsupp.single T 1).support = (D - Finsupp.single T 1).support)
    (hΘA : a • Divisor.toRDivisor H ≤ Θ0 - Finsupp.single T 1)
    (hΘΔ : Θ0 - Finsupp.single T 1 ≤ D - Finsupp.single T 1) :
    Θ0.coeff T = 1 ∧
      (∀ P, P ≠ T → 0 ≤ Θ0.coeff P ∧ Θ0.coeff P ≤ D.coeff P ∧ Θ0.coeff P < 1) ∧
      (∀ P, Θ0.coeff P ≠ 0 ↔ D.coeff P ≠ 0) := by
  classical
  have hA : ∀ P, 0 ≤ (a • Divisor.toRDivisor H).coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    have : (0 : ℤ) ≤ H.coeff P := by simpa [DivisorWithCoeffs.coeff_apply] using hH₀ P
    exact mul_nonneg ha.le (by exact_mod_cast this)
  have hle1 : ∀ P, (a • Divisor.toRDivisor H).coeff P ≤ (Θ0 - Finsupp.single T 1).coeff P :=
    fun P => hΘA P
  have hle2 : ∀ P, (Θ0 - Finsupp.single T 1).coeff P ≤ (D - Finsupp.single T 1).coeff P :=
    fun P => hΘΔ P
  have hT1 : Θ0.coeff T = 1 := by
    have h1 := hle1 T
    rw [coeff_sub_single_self] at h1
    have h2 : (a • Divisor.toRDivisor H).coeff T = 0 := by
      rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, hHT]; simp
    rw [h2] at h1
    linarith [(hbd T).2]
  have hne : ∀ P, P ≠ T → 0 ≤ Θ0.coeff P ∧ Θ0.coeff P ≤ D.coeff P ∧ Θ0.coeff P < 1 := by
    intro P hP
    have h1 := hle1 P
    have h2 := hle2 P
    rw [coeff_sub_single_ne Θ0 hP] at h1 h2
    rw [coeff_sub_single_ne D hP] at h2
    have h3 := hA P
    exact ⟨by linarith, h2, by linarith [hDlt P hP]⟩
  refine ⟨hT1, hne, fun P => ?_⟩
  by_cases hP : P = T
  · rw [hP, hT1, hD1]
  · have h := Finset.ext_iff.1 hΘsupp P
    simp only [Finsupp.mem_support_iff] at h
    have h' : (Θ0 - Finsupp.single T (1 : ℝ)).coeff P ≠ 0 ↔
        (D - Finsupp.single T (1 : ℝ)).coeff P ≠ 0 := h
    rwa [coeff_sub_single_ne Θ0 hP, coeff_sub_single_ne D hP] at h'

/-- Log smoothness depends only on the support. -/
private theorem isLogSmooth_of_support {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X] {D Θ0 : RDivisor X}
    (hD : IsLogSmooth sX D) (hlp : IsLogPair sX Θ0)
    (hsupp : ∀ P, Θ0.coeff P ≠ 0 ↔ D.coeff P ≠ 0) : IsLogSmooth sX Θ0 := by
  classical
  refine ⟨hlp, hD.isSmoothScheme, ?_⟩
  have : MMP.Intersection.reducedDivisor Θ0 = MMP.Intersection.reducedDivisor D := by
    unfold MMP.Intersection.reducedDivisor
    congr 1
    ext P
    simp only [Finsupp.mem_support_iff]
    exact hsupp P
  rw [this]
  exact hD.isSNCDivisor

/-- **The data of a log canonical model.** A log canonical model over a normal projective variety
is a weak log canonical model, and its target is a normal projective variety of the same
dimension. -/
private theorem model_data {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsLogCanonicalModel sX sY π πY n K Δ φ) :
    RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ ∧ IsNormalVariety ℂ sY ∧
      topologicalKrullDim Y = (n : WithBot ℕ∞) ∧ Mori.IsProjectiveVariety ℂ sX ∧
      Mori.IsProjectiveVariety ℂ sY := by
  classical
  obtain ⟨H, hH⟩ := hφ.exists_isAmpleModel
  have hXn : IsNormalVariety ℂ sX := hφ.isLogCanonical.1.isNormalVariety
  have hbc := hφ.isBirationalContractionOver
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective hπ
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  have hYn : IsNormalVariety ℂ sY := ⟨hYp.toIsVariety, inferInstance⟩
  haveI : QuasiCompact sY := hYp.toIsVariety.toQuasiCompact
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  haveI : IsNormal U := hUn.2
  haveI : LocallyOfFiniteType sU := hUn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  have hsemi := hH.isSemiampleModel hXn hXp hUp hπ hπY hbc.isBirational
  have hlin := hH.rLinearlyEquivalentOver_transformDivisor hXn hXp hUn hUp hπ hπY
    hbc.isBirational
  have hnum := hlin.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY)
  have hamp := IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hYp hUp hπY
    hH.isRelativelyAmple hnum
  have hK : K.IsCanonicalDivisor sX n := hφ.isLogCanonical.2.1
  refine ⟨⟨hφ.isLogCanonical, hφ.isQuasiProjectiveVariety_target, hsemi.isNonPositive,
    hamp.isRelativelyNef sY⟩,
    hYn, ?_, hXp, hYp⟩
  obtain ⟨W, p, q, hpq, hWl, hWnor, -⟩ := hsemi.isNonPositive.exists_commonResolution
  haveI := hWl
  haveI := hWnor
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI : QuasiCompact (p ≫ sX) := hWv.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hqs]; exact hWv
  have hnX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  haveI := hXn.1
  haveI := hYn.1
  haveI := hWv.1
  haveI := hWq.1
  have hdW : topologicalKrullDim W = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hnX
  exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
    hpq.isBirationalMorphism_snd).trans hdW

/-- A log canonical model with `⌊Θ⌋ = T` and `φ_* T ≠ 0` gives a restriction setting. -/
private theorem isRestrictionSetting_of {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) (hY : Fourfold.IsQFactorial sY)
    {n : ℕ} {K : Divisor X} {Θ0 : RDivisor X} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsLogCanonicalModel sX sY π πY n K Θ0 φ) (hsm : IsLogSmooth sX Θ0)
    {T : Mori.PrimeDivisor X} (hT : DivisorWithCoeffs.roundDown Θ0 = Finsupp.single T 1)
    (hφT : Mori.RationalMap.transformPrimeDivisor φ T ≠ none) :
    IsRestrictionSetting sX sY sU π πY n K Θ0 φ := by
  classical
  refine ⟨hUp, hUn, hπU, hπY, hπ, hY, hsm, ⟨T, hT⟩, (model_data hUn hUp hπU hπY hφ).1, ?_⟩
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hφT
  rw [hT, Mori.RationalMap.transformDivisor_single_of_eq_some hQ]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

private theorem isCartierCombination_neg' {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D : RDivisor X} (h : IsCartierCombination D) : IsCartierCombination (-D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  exact ⟨m, -r, L, hL, by simp [neg_smul, Finset.sum_neg_distrib]⟩

private theorem isCartierCombination_sub' {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  rw [sub_eq_add_neg]
  exact Helpers_lem_bsl_snc_terminal.isCartierCombination_add h (isCartierCombination_neg' h')

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` has a
discrepancy computed with these choices. -/
private theorem exists_isDiscrepancyWith_of_presentation' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver ℂ sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- **Terminality is preserved by lowering the boundary.** -/
private theorem isTerminalPair_of_le {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Ψ Ψ' : RDivisor X} (hΨ : IsTerminalPair sX Ψ) (h0 : 0 ≤ Ψ') (hle : Ψ' ≤ Ψ)
    (hC : IsCartierCombination (Ψ - Ψ')) : IsTerminalPair sX Ψ' := by
  classical
  obtain ⟨hX, hΨ0, n₀, K₀, hK₀, hKΨ₀⟩ := hΨ.toIsLogPair
  have hKΨ'₀ : IsCartierCombination (Divisor.toRDivisor K₀ + Ψ') := by
    have := isCartierCombination_sub' hKΨ₀ hC
    rwa [show Divisor.toRDivisor K₀ + Ψ - (Ψ - Ψ') = Divisor.toRDivisor K₀ + Ψ' by abel] at this
  refine ⟨⟨hX, DivisorWithCoeffs.isEffective_iff_nonneg.mpr h0, n₀, K₀, hK₀, hKΨ'₀⟩, ?_⟩
  intro n K E hE b hb
  obtain ⟨a', ha', rfl⟩ := hb
  obtain ⟨hK, hC0', hF, E', ω, m, r, L, hE', hω, hwd⟩ := id ha'
  obtain ⟨hX', hn, hω0, -⟩ := hwd
  have hKΨ : IsCartierCombination (Divisor.toRDivisor K + Ψ) := by
    have := Helpers_lem_bsl_snc_terminal.isCartierCombination_add hC0' hC
    rwa [show Divisor.toRDivisor K + Ψ' + (Ψ - Ψ') = Divisor.toRDivisor K + Ψ by abel] at this
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hKΨ
  rw [← hω] at hsum₂
  obtain ⟨a, ha⟩ := exists_isDiscrepancyWith_of_presentation' hX' hn hω0 hLc₂ hsum₂ E'
  have hdisc : IsDiscrepancy sX n K Ψ E.valuation a :=
    ⟨hK, hKΨ, hF, E', ω, m₂, r₂, L₂, hE', hω, ha⟩
  have h1 := hΨ.one_lt_logDiscrepancy n K E hE (1 + a) ⟨a, hdisc, rfl⟩
  have h2 := IsDiscrepancy.le_of_le hdisc ha' hle
  linarith

/-- A divisor which has a restriction has coefficient zero along the divisor. -/
private theorem coeff_eq_zero_of_isRestriction' {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, h0 i]
  simp

/-- A restriction of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isRestriction_target {X S : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X}
    {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, -, hP, hG⟩ := h
  refine ⟨m, r, L', fun i => ?_, ?_⟩
  · obtain ⟨hB, hpb⟩ := hP i
    exact hpb.isCartier (hL i)
  · rw [hG]
    simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]

end Aux

section Core

/-- **The restriction of one model to `T`.** Let `φ : X ⤏ Y` be a log canonical model of `K + Θ₀`
over `U` with `⌊Θ₀⌋ = T` and `φ_* T ≠ 0`, where `(X, Θ₀)` is log smooth. Then `T_i = φ_* T` is a
normal prime divisor of `Y`, the induced map `τ : T ⤏ T_i` is a birational contraction over `U`,
and there is `Ξ` with `C ≤ Ξ ≤ Θ⁺` such that `τ` is a weak log canonical model of `K_T + Ξ` over
`U`, `(T, Ξ)` is klt and `τ_* Ξ = Diff_{T_i}(φ_* Θ₀ - T_i)`. -/
private theorem perIndex_core {m : ℕ} {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {T : Mori.PrimeDivisor X}
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [CompactSpace T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    [LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sX)]
    {D : RDivisor X} (hD1 : D.coeff T = 1)
    {A : RDivisor X} (hA0 : 0 ≤ A) (hAnef : IsRelativelyNef ℂ sX π A)
    {Cr : RDivisor T.idealSheaf.subscheme}
    (hCr : RDivisor.IsRestriction T.idealSheaf.subschemeι T A Cr)
    {Θp : RDivisor T.idealSheaf.subscheme}
    (hΘp : RDivisor.IsRestriction T.idealSheaf.subschemeι T (D - Finsupp.single T 1) Θp)
    (hΘpterm : IsTerminalPair (T.idealSheaf.subschemeι ≫ sX) Θp)
    {KT : Divisor T.idealSheaf.subscheme}
    (hKT : KT.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sX) m)
    {Θ0 : RDivisor X} (hΘ0 : IsLogSmooth sX Θ0)
    (hΘ0T : DivisorWithCoeffs.roundDown Θ0 = Finsupp.single T 1)
    (hΘ0D : Θ0 - Finsupp.single T 1 ≤ D - Finsupp.single T 1)
    (hAΘ : A ≤ Θ0 - Finsupp.single T 1)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] [Y.IsSeparated]
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) (hY : Fourfold.IsQFactorial sY)
    {K : Divisor X} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsLogCanonicalModel sX sY π πY (m + 1) K Θ0 φ)
    (hφT : Mori.RationalMap.transformPrimeDivisor φ T ≠ none) :
    ∃ (Ti : Mori.PrimeDivisor Y) (hTi : Mori.RationalMap.transformPrimeDivisor φ T = some Ti)
      (_ : IsIntegral Ti.idealSheaf.subscheme) (_ : IsLocallyNoetherian Ti.idealSheaf.subscheme)
      (_ : CompactSpace Ti.idealSheaf.subscheme) (_ : IsNormal Ti.idealSheaf.subscheme)
      (Ψ : RDivisor Ti.idealSheaf.subscheme) (Ξ : RDivisor T.idealSheaf.subscheme),
      IsPurelyLogTerminal sY (Mori.RationalMap.transformDivisor φ Θ0) ∧
      DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor φ Θ0) =
        Finsupp.single Ti 1 ∧
      RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m
        (Mori.RationalMap.transformDivisor φ Θ0 - Finsupp.single Ti 1) Ψ ∧
      RationalMap.IsBirationalContractionOver (T.idealSheaf.subschemeι ≫ π)
        (Ti.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hTi) ∧
      (∀ Q, 0 ≤ Ξ.coeff Q ∧ Ξ.coeff Q ≤ Θp.coeff Q) ∧ Cr ≤ Ξ ∧
      Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hTi) Ξ = Ψ ∧
      IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sX) m KT Ξ ∧
      RationalMap.IsWeakLogCanonicalModel (T.idealSheaf.subschemeι ≫ sX)
        (Ti.idealSheaf.subschemeι ≫ sY) (T.idealSheaf.subschemeι ≫ π)
        (Ti.idealSheaf.subschemeι ≫ πY) m KT Ξ (RationalMap.inducedMap φ hTi) := by
  classical
  have hsm : IsSmoothScheme sX := hΘ0.isSmoothScheme
  have hcartAll : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  have hrange : Set.range T.idealSheaf.subschemeι.base = (T.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hb : IsBoundary Θ0 := hφ.isLogCanonical.1.isBoundary
  obtain ⟨hΘ01, hΘ0lt⟩ := coeff_of_roundDown_eq_single hΘ0T
  have hΘ0T1 : Θ0.coeff T = 1 := le_antisymm (hb T).2 hΘ01
  have hrs := isRestrictionSetting_of hUn hUp hπ hπU hπY hY hφ hΘ0 hΘ0T hφT
  obtain ⟨Ti, hTi, hplt, hΓT, hTn⟩ := hrs.isPurelyLogTerminal_transformDivisor hΘ0T
  haveI : IsIntegral Ti.idealSheaf.subscheme := Ti.integral
  haveI : IsLocallyNoetherian Ti.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Ti.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace Ti.idealSheaf.subscheme :=
    Ti.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsNormal Ti.idealSheaf.subscheme := hTn
  have hcartQ : ∀ (D' : RDivisor X), ∀ Q ∈ D'.support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor X)) :=
    fun D' Q _ => ⟨1, one_pos, by simpa using hcartAll _⟩
  have hcoeffΘ0 : (Θ0 - Finsupp.single T (1 : ℝ)).coeff T = 0 := by
    rw [coeff_sub_single_self, hΘ0T1]; norm_num
  have hcartΘ0 : IsCartierCombination (Θ0 - Finsupp.single T (1 : ℝ)) :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartAll _
  obtain ⟨ΘT, hΘT⟩ := (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hrange _
    hcartΘ0 hcoeffΘ0).exists
  have hΘ0nn : 0 ≤ Θ0 - Finsupp.single T (1 : ℝ) := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.mp ?_
    intro P
    by_cases hP : P = T
    · rw [hP, coeff_sub_single_self, hΘ0T1]; norm_num
    · rw [coeff_sub_single_ne _ hP]; exact (hb P).1
  have hΘT0 : 0 ≤ ΘT :=
    ((RDivisor.isCartierCombination_and_isRestriction_nonneg T.idealSheaf.subschemeι T hrange _
      hΘ0nn hcoeffΘ0 (hcartQ _)).2 ΘT hΘT).1
  have hle : ∀ P, Θ0.coeff P ≤ D.coeff P := fun P => by
    by_cases hP : P = T
    · rw [hP, hΘ0T1, hD1]
    · have h := hΘ0D P
      have h' : (Θ0 - Finsupp.single T (1 : ℝ)).coeff P ≤
          (D - Finsupp.single T (1 : ℝ)).coeff P := h
      rwa [coeff_sub_single_ne _ hP, coeff_sub_single_ne _ hP] at h'
  have hDΘ : ∀ P, (D - Θ0).coeff P = D.coeff P - Θ0.coeff P := fun P => by
    simp [DivisorWithCoeffs.coeff_apply]
  have hD0 : 0 ≤ D - Θ0 := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.mp ?_
    intro P
    rw [hDΘ]
    linarith [hle P]
  have hDΘT : (D - Θ0).coeff T = 0 := by rw [hDΘ, hD1, hΘ0T1]; norm_num
  have hG := RDivisor.IsRestriction.smul_add_smul hΘp hΘT 1 (-1)
  have e1 : (1 : ℝ) • (D - Finsupp.single T (1 : ℝ)) + (-1 : ℝ) • (Θ0 - Finsupp.single T (1 : ℝ)) =
      D - Θ0 := by module
  have e2 : (1 : ℝ) • Θp + (-1 : ℝ) • ΘT = Θp - ΘT := by module
  rw [e1, e2] at hG
  have hGnn : 0 ≤ Θp - ΘT :=
    ((RDivisor.isCartierCombination_and_isRestriction_nonneg T.idealSheaf.subschemeι T hrange _
      hD0 hDΘT (hcartQ _)).2 _ hG).1
  have hΘTle : ΘT ≤ Θp := sub_nonneg.mp hGnn
  have hterm : IsTerminalPair (T.idealSheaf.subschemeι ≫ sX) ΘT :=
    isTerminalPair_of_le hΘpterm hΘT0 hΘTle (isCartierCombination_of_isRestriction_target hG)
  have hτ := hrs.isBirationalContractionOver_inducedMap hΘ0T hTi hΘT hterm
  obtain ⟨W, p, q, R, f, g, Θ_R, Ψ_R, σ, ρ, ρ_T, hAR⟩ := hrs.exists_isAdaptedResolution hΘ0T hTi
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : RDivisor Ti.idealSheaf.subscheme,
      RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m
        (Mori.RationalMap.transformDivisor φ Θ0 - Finsupp.single Ti 1) Ψ :=
    ⟨_, hAR.isFormIndependentDifferent⟩
  have hklt := (hrs.isKawamataLogTerminal_liftDivisor hΘ0T hTi hΘT hterm hτ hΨ).2 KT hKT
  have hwk := (hrs.isWeakLogCanonicalModel_inducedMap hΘ0T hTi hΘT hterm hτ hΨ KT hKT).2
  have hpush := hrs.transformDivisor_liftDivisor_inducedMap hΘ0T hTi hΘT hterm hτ hΨ
  have hCr0 : 0 ≤ Cr :=
    ((RDivisor.isCartierCombination_and_isRestriction_nonneg T.idealSheaf.subschemeι T hrange _
      hA0 (coeff_eq_zero_of_isRestriction' hCr) (hcartQ _)).2 Cr hCr).1
  have hbd2 := hrs.le_liftDivisor_and_liftDivisor_le hΘ0T hTi hτ hΘT hΨ hA0 hAnef
    (sub_nonneg.mpr hAΘ) hCr
  refine ⟨Ti, hTi, inferInstance, inferInstance, inferInstance, hTn, Ψ,
    RationalMap.liftDivisor (RationalMap.inducedMap φ hTi) ΘT Ψ, hplt, hΓT, hΨ, hτ,
    fun Q => ⟨(hCr0 Q).trans (hbd2.1 Q), (hbd2.2 Q).trans (hΘTle Q)⟩, hbd2.1, hpush, hklt, hwk⟩

end Core

section Data

/-- The possible coefficients of the differents and restricted components. -/
private def coeffSet (M J : ℕ) : Set ℝ :=
  {x | ∃ m j : ℕ, m ≤ M ∧ j ≤ J ∧ (x = 1 - 1 / (m : ℝ) ∨ x = (j : ℝ) / m)}

private theorem coeffSet_finite (M J : ℕ) : (coeffSet M J).Finite := by
  have hS : ((Set.Iic M) ×ˢ (Set.Iic J) : Set (ℕ × ℕ)).Finite :=
    (Set.finite_Iic M).prod (Set.finite_Iic J)
  refine ((hS.image (fun p : ℕ × ℕ => 1 - 1 / (p.1 : ℝ))).union
    (hS.image (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1))).subset ?_
  rintro x ⟨m, j, hm, hj, h | h⟩
  · exact Or.inl ⟨(m, j), ⟨hm, hj⟩, h.symm⟩
  · exact Or.inr ⟨(m, j), ⟨hm, hj⟩, h.symm⟩

private theorem zero_mem_coeffSet (M J : ℕ) : (0 : ℝ) ∈ coeffSet M J :=
  ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Or.inr (by simp)⟩

/-- The set of coefficients attached to the bounds `c` and `β`. -/
private noncomputable def coeffSetOf (c β : ℝ) : Set ℝ :=
  coeffSet ⌊1 / (1 - c)⌋₊ ⌊(⌊1 / (1 - c)⌋₊ : ℝ) * c / β⌋₊

private theorem coeffSetOf_finite (c β : ℝ) : (coeffSetOf c β).Finite :=
  coeffSet_finite _ _

private theorem zero_mem_coeffSetOf (c β : ℝ) : (0 : ℝ) ∈ coeffSetOf c β :=
  zero_mem_coeffSet _ _

/-- A finitely supported function bounded above by `1` is bounded by some `c < 1`. -/
private theorem exists_bound_lt_one {ι : Type*} (f : ι →₀ ℝ) (h : ∀ i, f i < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, f i ≤ c := by
  classical
  by_cases hs : f.support.Nonempty
  · obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image f.support f hs
    refine ⟨max 0 (f i₀), le_max_left _ _, max_lt one_pos (h i₀), fun i => ?_⟩
    by_cases hi : i ∈ f.support
    · exact (hmax i hi).trans (le_max_right _ _)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact le_max_left _ _
  · refine ⟨0, le_rfl, one_pos, fun i => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have : f i = 0 := Finsupp.notMem_support_iff.mp (by rw [hs]; simp)
    rw [this]

/-- The restriction of the boundary `D - T` of a log smooth pair with `⌊D⌋ = T` to `T` has
coefficients in `[0, 1)`. -/
private theorem coeff_restriction_lt_one {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {D : RDivisor X} (hD : IsLogSmooth sX D) {T : Mori.PrimeDivisor X}
    (hDT : DivisorWithCoeffs.roundDown D = Finsupp.single T 1) (hD1 : D.coeff T = 1)
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {Θp : RDivisor T.idealSheaf.subscheme}
    (hΘp : RDivisor.IsRestriction T.idealSheaf.subschemeι T (D - Finsupp.single T 1) Θp) :
    ∀ Q, 0 ≤ Θp.coeff Q ∧ Θp.coeff Q < 1 := by
  classical
  have hX : Mori.IsVariety ℂ sX := hD.isLogPair.isNormalVariety.1
  have hsm : IsSmoothScheme sX := hD.isSmoothScheme
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hX
  haveI hsmX : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  haveI : IsSmoothVariety ℂ sX := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX
  have hS := hD.isSNCDivisor
  have hDnn : ∀ P, 0 ≤ D.coeff P := fun P => hD.isLogPair.isEffective P
  obtain ⟨-, hDc⟩ := coeff_of_roundDown_eq_single hDT
  have hrange : Set.range T.idealSheaf.subschemeι.base = (T.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  set S : Divisor X := MMP.Intersection.reducedDivisor D with hSdef
  have hSc : ∀ P, S.coeff P = if P ∈ D.support then 1 else 0 := fun P =>
    MMP.Intersection.coeff_reducedDivisorOf D.support P
  have hTS : T ∈ S.support := by
    have hTD : T ∈ D.support := by
      refine Finsupp.mem_support_iff.mpr (show D.coeff T ≠ 0 by rw [hD1]; exact one_ne_zero)
    refine Finsupp.mem_support_iff.mpr (show S.coeff T ≠ 0 by rw [hSc, if_pos hTD]; exact one_ne_zero)
  set 𝒢S : Finset (Mori.PrimeDivisor X) := S.support.erase T with h𝒢S
  have hT𝒢S : T ∉ 𝒢S := Finset.notMem_erase T _
  have hSw : DivisorWithCoeffs.IsSNC sX S := MMP.Flips.IsSNCDivisor.isSNC hXv hsm hS
  have hsncS : DivisorWithCoeffs.IsSNC sX
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢S, Finsupp.single G (1 : ℤ)) :=
    isSNC_single_add_sum hSw T 𝒢S hTS (fun G hG => (Finset.mem_erase.mp hG).2)
  haveI hZsm : Smooth (T.idealSheaf.subschemeι ≫ sX) :=
    MMP.Mori.IsSmoothScheme.smooth (hS.2.1 T hTS)
  obtain ⟨hlenS, -⟩ := exists_restrict_data hX hsm T.idealSheaf.subschemeι hrange (Iso.refl _)
    (Category.id_comp _) 𝒢S hT𝒢S hsncS
  have hcΓ : ∀ P, P ≠ T → (D - Finsupp.single T (1 : ℝ)).coeff P = D.coeff P :=
    fun P hP => coeff_sub_single_ne D hP
  have hΓrep : D - Finsupp.single T (1 : ℝ) =
      ∑ G ∈ 𝒢S, (D - Finsupp.single T (1 : ℝ)).coeff G • Divisor.toRDivisor (sing G) := by
    refine eq_sum_coeff_smul 𝒢S _ (fun P hP => ?_)
    by_cases hPT : P = T
    · rw [hPT, coeff_sub_single_self, hD1]; norm_num
    · rw [hcΓ P hPT]
      have hPS : P ∉ S.support := fun h => hP (Finset.mem_erase.mpr ⟨hPT, h⟩)
      by_contra hne
      apply hPS
      have hPD : P ∈ D.support := Finsupp.mem_support_iff.mpr hne
      exact Finsupp.mem_support_iff.mpr
        (show S.coeff P ≠ 0 by rw [hSc, if_pos hPD]; exact one_ne_zero)
  obtain ⟨hresS, hcartS⟩ := isRestriction_sum sX T.idealSheaf.subschemeι hcart hrange 𝒢S hT𝒢S
    (fun G => (D - Finsupp.single T (1 : ℝ)).coeff G) _ hΓrep
  have hΘpeq : Θp = ∑ G ∈ 𝒢S, (D - Finsupp.single T (1 : ℝ)).coeff G •
      Divisor.toRDivisor (DivisorWithCoeffs.restrict T.idealSheaf.subschemeι (sing G)) :=
    (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hrange _ hcartS
      (by rw [coeff_sub_single_self, hD1]; norm_num)).unique hΘp hresS
  intro Q
  have hΘpc : Θp.coeff Q = ∑ G ∈ 𝒢S,
      (G.intersectionLength T.idealSheaf.subschemeι Q : ℝ) * D.coeff G := by
    rw [hΘpeq, coeff_sum_smul_toRDivisor']
    refine Finset.sum_congr rfl fun G hG => ?_
    have hGT : G ≠ T := ne_of_mem_of_not_mem hG hT𝒢S
    obtain ⟨-, -, hc⟩ := exists_isPullback_single sX T.idealSheaf.subschemeι hrange hGT
    rw [hc Q, hcΓ G hGT]
    simp [mul_comm]
  rw [hΘpc]
  exact sum_mul_lt_of_sum_le_one 𝒢S (fun G => G.intersectionLength T.idealSheaf.subschemeι Q)
    D.coeff 1 one_pos (fun G _ => hDnn G)
    (fun G hG => (hDc G (ne_of_mem_of_not_mem hG hT𝒢S)).2) (hlenS Q)

/-- The restriction of the zero divisor is zero. -/
private theorem isRestriction_zero' {X S : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) (P : Mori.PrimeDivisor X) :
    RDivisor.IsRestriction j P 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
    fun i => i.elim0, by simp⟩

/-- Coefficients of push-forwards along the induced map of a birational contraction. -/
private theorem tau_facts {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated] (hXvar : Mori.IsVariety ℂ sX) (hYvar : Mori.IsVariety ℂ sY)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    [IsIntegral S.idealSheaf.subscheme] [IsLocallyNoetherian S.idealSheaf.subscheme]
    [IsNormal S.idealSheaf.subscheme] [CompactSpace S.idealSheaf.subscheme]
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {φ : X.RationalMap Y} (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    {π' : S.idealSheaf.subscheme ⟶ U} {π'' : T.idealSheaf.subscheme ⟶ U}
    (hτ : RationalMap.IsBirationalContractionOver π' π'' (RationalMap.inducedMap φ hST)) :
    (∀ (B : RDivisor S.idealSheaf.subscheme) {P : Mori.PrimeDivisor S.idealSheaf.subscheme}
      {Q : Mori.PrimeDivisor T.idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) P = some Q →
      (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) B).coeff Q =
        B.coeff P) ∧
    (∀ P : Mori.PrimeDivisor T.idealSheaf.subscheme,
      ∃ Q, Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q = some P) ∧
    (∀ {Q Q' : Mori.PrimeDivisor S.idealSheaf.subscheme}
      {P : Mori.PrimeDivisor T.idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q = some P →
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q' = some P →
      Q' = Q) := by
  classical
  set τ := RationalMap.inducedMap φ hST with hτdef
  haveI := hXvar
  haveI := hYvar
  have hSvar : Mori.IsVariety ℂ (S.idealSheaf.subschemeι ≫ sX) := by
    haveI : IsSeparated (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : LocallyOfFiniteType (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : QuasiCompact (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    exact ⟨⟩
  have hTvar : IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sY) := by
    refine ⟨?_, inferInstance⟩
    haveI : IsSeparated (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    haveI : LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    haveI : QuasiCompact (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    exact ⟨⟩
  have hcoeff : ∀ (B : RDivisor S.idealSheaf.subscheme)
      {P : Mori.PrimeDivisor S.idealSheaf.subscheme}
      {Q : Mori.PrimeDivisor T.idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor τ P = some Q →
      (Mori.RationalMap.transformDivisor τ B).coeff Q = B.coeff P := fun B P Q hPQ =>
    hτ.coeff_transformDivisor hSvar hTvar hPQ B
  have hex : ∀ P : Mori.PrimeDivisor T.idealSheaf.subscheme,
      ∃ Q, Mori.RationalMap.transformPrimeDivisor τ Q = some P := by
    intro P
    by_contra hne
    exact hτ.not_isInverseExceptional P fun Q hQ => hne ⟨Q, hQ⟩
  refine ⟨hcoeff, hex, ?_⟩
  intro Q Q' P hQ hQ'
  have h1 := hcoeff (Finsupp.single Q 1) hQ
  have h2 := hcoeff (Finsupp.single Q 1) hQ'
  rw [h1] at h2
  by_contra hne
  simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hne] at h2

/-- **Finiteness of the data on `T_i`.** Under the setting of one model, the different of `0`
and the restrictions of the transforms of the components of `Θ₀ - T` have coefficients in a finite
set depending only on `c` and `β` and are supported in the support of
`Ψ = Diff_{T_i}(φ_* Θ₀ - T_i)`. -/
private theorem perIndex_data {m : ℕ} {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hXv : Mori.IsVariety ℂ sX) (hYn : IsNormalVariety ℂ sY) (hY : Fourfold.IsQFactorial sY)
    (hn : topologicalKrullDim Y = (m + 1 : ℕ))
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hbc : RationalMap.IsBirationalContractionOver π πY φ)
    {Θ0 : RDivisor X} {T : Mori.PrimeDivisor X} (hΘ0T1 : Θ0.coeff T = 1)
    {Ti : Mori.PrimeDivisor Y} (hTi : Mori.RationalMap.transformPrimeDivisor φ T = some Ti)
    [IsIntegral Ti.idealSheaf.subscheme] [IsLocallyNoetherian Ti.idealSheaf.subscheme]
    [CompactSpace Ti.idealSheaf.subscheme] [IsNormal Ti.idealSheaf.subscheme]
    (hΓ : IsPurelyLogTerminal sY (Mori.RationalMap.transformDivisor φ Θ0))
    (hΓT : DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor φ Θ0) =
      Finsupp.single Ti 1)
    {Ψ : RDivisor Ti.idealSheaf.subscheme}
    (hΨ : RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m
      (Mori.RationalMap.transformDivisor φ Θ0 - Finsupp.single Ti 1) Ψ)
    {c β : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hβ : 0 < β) (hΨc : ∀ P, Ψ.coeff P ≤ c)
    (hβΘ : ∀ B : Mori.PrimeDivisor X, B ≠ T → Θ0.coeff B ≠ 0 → β ≤ Θ0.coeff B) :
    ∃ Φ : RDivisor Ti.idealSheaf.subscheme,
      RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m 0 Φ ∧
      (∀ P, Φ.coeff P ∈ coeffSetOf c β) ∧ Φ.support ⊆ Ψ.support ∧
      ∀ B : Mori.PrimeDivisor X, B ≠ T → Θ0.coeff B ≠ 0 →
        ∃ R : RDivisor Ti.idealSheaf.subscheme,
          RDivisor.IsRestriction Ti.idealSheaf.subschemeι Ti
            (Mori.RationalMap.transformDivisor φ (Finsupp.single B 1)) R ∧
          (∀ P, R.coeff P ∈ coeffSetOf c β) ∧ R.support ⊆ Ψ.support := by
  classical
  set Γ := Mori.RationalMap.transformDivisor φ Θ0 with hΓdef
  have hcoeff : ∀ (E : RDivisor X) {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y},
      Mori.RationalMap.transformPrimeDivisor φ P = some Q →
      (Mori.RationalMap.transformDivisor φ E).coeff Q = E.coeff P :=
    fun E P Q h => hbc.coeff_transformDivisor hXv hYn h E
  have hex : ∀ Q : Mori.PrimeDivisor Y,
      ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    intro Q
    by_contra h
    exact hbc.not_isInverseExceptional Q fun P hP => h ⟨P, hP⟩
  have hinj : ∀ {P P' : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y},
      Mori.RationalMap.transformPrimeDivisor φ P = some Q →
      Mori.RationalMap.transformPrimeDivisor φ P' = some Q → P' = P := by
    intro P P' Q h h'
    have h1 := hcoeff (Finsupp.single P 1) h
    have h2 := hcoeff (Finsupp.single P 1) h'
    rw [h1] at h2
    by_contra hne
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hne] at h2
  have hΓTi : Γ.coeff Ti = 1 := by rw [hcoeff Θ0 hTi, hΘ0T1]
  have hP : Set.range Ti.idealSheaf.subschemeι.base = (Ti.support : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hβΓ : ∀ B' ∈ (Γ - Finsupp.single Ti 1).support, β ≤ Γ.coeff B' := by
    intro B' hB'
    obtain ⟨B, hB⟩ := hex B'
    have hne : B' ≠ Ti := by
      intro h
      rw [h, Finsupp.mem_support_iff] at hB'
      apply hB'
      show (Γ - Finsupp.single Ti (1 : ℝ)).coeff Ti = 0
      rw [coeff_sub_single_self, hΓTi]; norm_num
    have hΓB' : Γ.coeff B' = Θ0.coeff B := hcoeff Θ0 hB
    have hBT : B ≠ T := by
      intro h
      rw [h] at hB
      exact hne (Option.some.inj (hB.symm.trans hTi))
    have hB0 : Θ0.coeff B ≠ 0 := by
      rw [← hΓB']
      have := Finsupp.mem_support_iff.mp hB'
      change (Γ - Finsupp.single Ti (1 : ℝ)).coeff B' ≠ 0 at this
      rwa [coeff_sub_single_ne _ hne] at this
    rw [hΓB']
    exact hβΘ B hBT hB0
  have hΓTi0 : (Γ - Finsupp.single Ti (1 : ℝ)).coeff Ti = 0 := by
    rw [coeff_sub_single_self, hΓTi]; norm_num
  obtain ⟨G₀, hG₀⟩ := (RDivisor.existsUnique_isRestriction Ti.idealSheaf.subschemeι Ti hP _
    (hY.isCartierCombination _) hΓTi0).exists
  have hG₀neg := hG₀.smul_add_smul hG₀ (-1) 0
  simp only [zero_smul, add_zero] at hG₀neg
  have hΦ : RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m 0
      (Ψ + (-1 : ℝ) • G₀) := by
    have := (RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff hP hΨ
      hG₀neg (Ψ + (-1 : ℝ) • G₀)).2 rfl
    rwa [show (Γ - Finsupp.single Ti (1 : ℝ) + (-1 : ℝ) • (Γ - Finsupp.single Ti (1 : ℝ)) :
      RDivisor Y) = 0 by module] at this
  have hfin := fun Q => IsPurelyLogTerminal.exists_coeff_different_zero_and_coeff_restriction
    hY hP hn hΓ hΓT hβ hc1 hβΓ hΨ hΨc hΦ Q
  have hsupp := IsPurelyLogTerminal.support_subset_support_different hY hΓ hP hΓT hn hΨ hΦ
  have hbound : ∀ (m' i : ℕ), 1 ≤ m' → m' ≤ ⌊1 / (1 - c)⌋₊ → (i : ℝ) ≤ m' * c / β →
      (i : ℝ) / m' ∈ coeffSetOf c β := by
    intro m' i hm'1 hm'M hi
    refine ⟨m', i, hm'M, ?_, Or.inr rfl⟩
    refine Nat.le_floor ?_
    refine hi.trans ?_
    have hmM : (m' : ℝ) ≤ (⌊1 / (1 - c)⌋₊ : ℝ) := by exact_mod_cast hm'M
    calc (m' : ℝ) * c / β = ((m' : ℝ) * c) * β⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((⌊1 / (1 - c)⌋₊ : ℝ) * c) * β⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmM hc0) (inv_nonneg.2 hβ.le)
      _ = (⌊1 / (1 - c)⌋₊ : ℝ) * c / β := (div_eq_mul_inv _ _).symm
  refine ⟨Ψ + (-1 : ℝ) • G₀, hΦ, fun Q => ?_, hsupp.1, ?_⟩
  · obtain ⟨m', hm'1, hm'M, hΦm, -⟩ := hfin Q
    rw [hΦm]
    exact ⟨m', 0, hm'M, Nat.zero_le _, Or.inl rfl⟩
  · intro B hBT hB0
    rcases hφB : Mori.RationalMap.transformPrimeDivisor φ B with _ | B'
    · refine ⟨0, ?_, fun P => ?_, ?_⟩
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hφB]
        exact isRestriction_zero' _ _
      · simpa using zero_mem_coeffSetOf c β
      · simp
    · have h1 : Mori.RationalMap.transformDivisor φ (Finsupp.single B (1 : ℝ)) =
          Finsupp.single B' 1 := Mori.RationalMap.transformDivisor_single_of_eq_some hφB 1
      have hB'Ti : B' ≠ Ti := by
        intro h
        rw [h] at hφB
        exact hBT (hinj hTi hφB)
      have hΓB' : Γ.coeff B' = Θ0.coeff B := hcoeff Θ0 hφB
      have hB'mem : B' ∈ (Γ - Finsupp.single Ti 1).support := by
        refine Finsupp.mem_support_iff.mpr ?_
        show (Γ - Finsupp.single Ti (1 : ℝ)).coeff B' ≠ 0
        rw [coeff_sub_single_ne _ hB'Ti, hΓB']
        exact hB0
      have hcoeff0 : DivisorWithCoeffs.coeff (Finsupp.single B' (1 : ℝ) : RDivisor Y) Ti = 0 := by
        simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hB'Ti]
      obtain ⟨R, hR⟩ := (RDivisor.existsUnique_isRestriction Ti.idealSheaf.subschemeι Ti hP _
        (hY.isCartierCombination _) hcoeff0).exists
      refine ⟨R, by rw [h1]; exact hR, fun P => ?_, ?_⟩
      · obtain ⟨m', hm'1, hm'M, -, hRB⟩ := hfin P
        obtain ⟨i, hi, hile⟩ := hRB B' hB'mem R hR
        rw [hi]
        exact hbound m' i hm'1 hm'M hile
      · exact hsupp.2 B' (by
          have := Finsupp.mem_support_iff.mp hB'mem
          exact this) R hR

end Data

section Pair

/-- **The data of one model.** For a log canonical model `φ` of `K + Θ₀` with `⌊Θ₀⌋ = T`, the
restriction `τ : T ⤏ T_i` is a weak log canonical model of `K_T + Ξ` with `C ≤ Ξ ≤ Θ⁺`, and the
different `Φ` of `0` and the restrictions of the transforms of the components of `Θ₀ - T` have
coefficients in a finite set and are supported on the images of the components of `Θ⁺`. -/
private theorem perIndex {m : ℕ} {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {T : Mori.PrimeDivisor X}
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [CompactSpace T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    [LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sX)]
    {D : RDivisor X} (hD1 : D.coeff T = 1)
    {A : RDivisor X} (hA0 : 0 ≤ A) (hAnef : IsRelativelyNef ℂ sX π A)
    {Cr : RDivisor T.idealSheaf.subscheme}
    (hCr : RDivisor.IsRestriction T.idealSheaf.subschemeι T A Cr)
    {Θp : RDivisor T.idealSheaf.subscheme}
    (hΘp : RDivisor.IsRestriction T.idealSheaf.subschemeι T (D - Finsupp.single T 1) Θp)
    (hΘpterm : IsTerminalPair (T.idealSheaf.subschemeι ≫ sX) Θp)
    {KT : Divisor T.idealSheaf.subscheme}
    (hKT : KT.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sX) m)
    {c β : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hβ : 0 < β) (hΘpc : ∀ Q, Θp.coeff Q ≤ c)
    {Θ0 : RDivisor X} (hΘ0 : IsLogSmooth sX Θ0)
    (hΘ0T : DivisorWithCoeffs.roundDown Θ0 = Finsupp.single T 1)
    (hΘ0D : Θ0 - Finsupp.single T 1 ≤ D - Finsupp.single T 1)
    (hAΘ : A ≤ Θ0 - Finsupp.single T 1)
    (hΘ0supp : ∀ P, Θ0.coeff P ≠ 0 ↔ D.coeff P ≠ 0)
    (hβΘ : ∀ B : Mori.PrimeDivisor X, B ≠ T → Θ0.coeff B ≠ 0 → β ≤ Θ0.coeff B)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] [Y.IsSeparated]
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) (hY : Fourfold.IsQFactorial sY)
    {K : Divisor X} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsLogCanonicalModel sX sY π πY (m + 1) K Θ0 φ)
    (hφT : Mori.RationalMap.transformPrimeDivisor φ T ≠ none) :
    ∃ (Ti : Mori.PrimeDivisor Y) (hTi : Mori.RationalMap.transformPrimeDivisor φ T = some Ti)
      (_ : IsIntegral Ti.idealSheaf.subscheme) (_ : IsLocallyNoetherian Ti.idealSheaf.subscheme)
      (_ : CompactSpace Ti.idealSheaf.subscheme) (_ : IsNormal Ti.idealSheaf.subscheme)
      (Ξ : RDivisor T.idealSheaf.subscheme),
      (∀ Q, 0 ≤ Ξ.coeff Q ∧ Ξ.coeff Q ≤ Θp.coeff Q) ∧ Cr ≤ Ξ ∧
      IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sX) m KT Ξ ∧
      RationalMap.IsWeakLogCanonicalModel (T.idealSheaf.subschemeι ≫ sX)
        (Ti.idealSheaf.subschemeι ≫ sY) (T.idealSheaf.subschemeι ≫ π)
        (Ti.idealSheaf.subschemeι ≫ πY) m KT Ξ (RationalMap.inducedMap φ hTi) ∧
      RationalMap.IsBirationalContractionOver (T.idealSheaf.subschemeι ≫ π)
        (Ti.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hTi) ∧
      (∃ Φ : RDivisor Ti.idealSheaf.subscheme,
        RDivisor.IsFormIndependentDifferent sY Ti.idealSheaf.subschemeι Ti m 0 Φ ∧
        ∀ P, Φ.coeff P ∈ coeffSetOf c β ∧ (Φ.coeff P ≠ 0 → ∃ Q,
          Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hTi) Q = some P ∧
            Θp.coeff Q ≠ 0)) ∧
      ∀ B : Mori.PrimeDivisor X, B ≠ T → D.coeff B ≠ 0 →
        ∃ R : RDivisor Ti.idealSheaf.subscheme,
          RDivisor.IsRestriction Ti.idealSheaf.subschemeι Ti
            (Mori.RationalMap.transformDivisor φ (Finsupp.single B 1)) R ∧
          ∀ P, R.coeff P ∈ coeffSetOf c β ∧ (R.coeff P ≠ 0 → ∃ Q,
            Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hTi) Q = some P ∧
              Θp.coeff Q ≠ 0) := by
  classical
  obtain ⟨Ti, hTi, h1, h2, h3, h4, Ψ, Ξ, hplt, hΓT, hΨ, hτ, hΞb, hCrΞ, hpush, hklt, hwk⟩ :=
    perIndex_core hUn hUp hπ hπU hD1 hA0 hAnef hCr hΘp hΘpterm hKT hΘ0 hΘ0T hΘ0D hAΘ hπY hY hφ
      hφT
  obtain ⟨-, hYn, hdimY, -, -⟩ := model_data hUn hUp hπU hπY hφ
  have hXv : Mori.IsVariety ℂ sX := hΘ0.isLogPair.isNormalVariety.1
  have hYv : Mori.IsVariety ℂ sY := hYn.1
  obtain ⟨hcoeff, hex, -⟩ := tau_facts hXv hYv hTi hτ
  have hΘ0T1 : Θ0.coeff T = 1 :=
    le_antisymm (hφ.isLogCanonical.1.isBoundary T).2 (coeff_of_roundDown_eq_single hΘ0T).1
  have hΨc : ∀ P, Ψ.coeff P ≤ c := by
    intro P
    obtain ⟨Q, hQ⟩ := hex P
    rw [← hpush, hcoeff Ξ hQ]
    exact (hΞb Q).2.trans (hΘpc Q)
  have hΨsupp : ∀ P, Ψ.coeff P ≠ 0 → ∃ Q,
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hTi) Q = some P ∧
        Θp.coeff Q ≠ 0 := by
    intro P hP
    obtain ⟨Q, hQ⟩ := hex P
    refine ⟨Q, hQ, fun h0 => hP ?_⟩
    rw [← hpush, hcoeff Ξ hQ]
    have := hΞb Q
    rw [h0] at this
    exact le_antisymm this.2 this.1
  obtain ⟨Φ, hΦ, hΦc, hΦs, hR⟩ := perIndex_data hXv hYn hY hdimY hφ.isBirationalContractionOver
    hΘ0T1 hTi hplt hΓT hΨ hc0 hc1 hβ hΨc hβΘ
  refine ⟨Ti, hTi, h1, h2, h3, h4, Ξ, hΞb, hCrΞ, hklt, hwk, hτ,
    ⟨Φ, hΦ, fun P => ⟨hΦc P, fun hne => hΨsupp P ?_⟩⟩, fun B hBT hDB => ?_⟩
  · exact Finsupp.mem_support_iff.mp (hΦs (Finsupp.mem_support_iff.mpr hne))
  · obtain ⟨R, hRr, hRc, hRs⟩ := hR B hBT ((hΘ0supp B).2 hDB)
    refine ⟨R, hRr, fun P => ⟨hRc P, fun hne => hΨsupp P ?_⟩⟩
    exact Finsupp.mem_support_iff.mp (hRs (Finsupp.mem_support_iff.mpr hne))

/-- The induced map depends only on the rational map. -/
private theorem inducedMap_congr {X Y : Scheme.{0}} [IsReduced X] [Y.IsSeparated]
    {φ φ' : X.RationalMap Y} (h : φ = φ') {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    (hST' : Mori.RationalMap.transformPrimeDivisor φ' S = some T) :
    RationalMap.inducedMap φ hST = RationalMap.inducedMap φ' hST' := by
  subst h
  rfl

/-- A map over `U` is a map over any base of `U`. -/
private theorem isOver_comp_hom' {X Y U Z : Scheme.{0}} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : MMP.Flips.RationalMap.IsOver π πY φ) (s : U ⟶ Z) :
    MMP.Flips.RationalMap.IsOver (π ≫ s) (πY ≫ s) φ := by
  unfold MMP.Flips.RationalMap.IsOver at hφ ⊢
  rw [← Scheme.RationalMap.compHom_compHom, hφ, Scheme.Hom.toRationalMap_comp]

/-- The coefficient of the push-forward along an isomorphism. -/
private theorem pdPush_apply {A B : Scheme.{0}} {R : Type*} [AddCommMonoid R] (η : A ≅ B)
    (D : DivisorWithCoeffs R A) (P : Mori.PrimeDivisor A) :
    (RationalMap.pdPush η D) (RationalMap.pdMap η P) = D P :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (φ := fun P => some (RationalMap.pdMap η P)) (E := P) rfl
    (fun E' h => by
      have h' := Option.some.inj h
      rw [← RationalMap.pdMap_symm η E', h', RationalMap.pdMap_symm]) D

/-- Two divisors which agree through the surjective `τ` correspond under the isomorphism `e`. -/
private theorem transformDivisor_inv_eq_of_data {X' A B : Scheme.{0}} [IsReduced X']
    [IsReduced B] [IsSeparated (A ↘ ⊤_ Scheme)] [IsSeparated (B ↘ ⊤_ Scheme)]
    (τ : X'.RationalMap A) (e : A ≅ B)
    (hex : ∀ P : Mori.PrimeDivisor A,
      ∃ Q, Mori.RationalMap.transformPrimeDivisor τ Q = some P)
    (GA : RDivisor A) (GB : RDivisor B)
    (h : ∀ Q, (Mori.RationalMap.transformPrimeDivisor τ Q).elim 0 GA.coeff =
      (Mori.RationalMap.transformPrimeDivisor (τ.compHom e.hom) Q).elim 0 GB.coeff) :
    Mori.RationalMap.transformDivisor e.inv.toRationalMap GB = GA := by
  classical
  have h1 : Mori.RationalMap.transformDivisor e.inv.toRationalMap GB =
      RationalMap.pdPush e.symm GB := RationalMap.transformDivisor_hom e.symm GB
  rw [h1]
  refine Finsupp.ext fun P => ?_
  obtain ⟨Q, hQ⟩ := hex P
  have hQ2 : Mori.RationalMap.transformPrimeDivisor (τ.compHom e.hom) Q =
      some (RationalMap.pdMap e P) := by
    rw [RationalMap.tpd_compHom, hQ]; rfl
  have hQ' := h Q
  rw [hQ, hQ2] at hQ'
  have hQ'' : GA.coeff P = GB.coeff (RationalMap.pdMap e P) := hQ'
  have h3 : (RationalMap.pdPush e.symm GB) (RationalMap.pdMap e.symm (RationalMap.pdMap e P)) =
      GB (RationalMap.pdMap e P) := pdPush_apply e.symm GB _
  rw [RationalMap.pdMap_symm e P] at h3
  rw [h3]
  exact hQ''.symm

/-- Two models of the same fibre are related by an isomorphism of the targets. -/
private theorem exists_iso_comp_of_eq {l : ℕ} {X A B : Scheme.{0}} {Z : Fin l → Scheme.{0}}
    (ψ : ∀ j, X.RationalMap (Z j)) {j j' : Fin l} (h : j = j') (ξ : Z j ≅ A) (ξ' : Z j' ≅ B)
    {τA : X.RationalMap A} {τB : X.RationalMap B} (hA : τA = (ψ j).compHom ξ.hom)
    (hB : τB = (ψ j').compHom ξ'.hom) : ∃ e : A ≅ B, τB = τA.compHom e.hom := by
  subst h
  subst hA
  subst hB
  refine ⟨ξ.symm ≪≫ ξ', ?_⟩
  rw [Scheme.RationalMap.compHom_compHom]
  congr 1
  simp

/-- A divisor whose transform is the prime divisor `Q` has the transform `Q`. -/
private theorem transformPrimeDivisor_eq_some_of_single {X Y : Scheme.{0}}
    (χ : X.RationalMap Y) {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformDivisor χ (Finsupp.single P (1 : ℝ)) =
      Finsupp.single Q 1) : Mori.RationalMap.transformPrimeDivisor χ P = some Q := by
  rcases hP : Mori.RationalMap.transformPrimeDivisor χ P with _ | E
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hP] at h
    exact absurd h.symm (by simp)
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hP] at h
    rw [Finsupp.single_left_injective one_ne_zero h]

/-- The transform of the prime divisor under a map from a variety to another is
`φ₂ ∘ φ₁⁻¹`. -/
private theorem exists_chi {X Y₁ Y₂ U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY₁ : Y₁ ⟶ Spec (.of ℂ)} {sY₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsIntegral Y₁] [IsIntegral Y₂]
    {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} {φ₁ : X.RationalMap Y₁} {φ₂ : X.RationalMap Y₂}
    [φ₁.IsDominant] (hX : IsNormalVariety ℂ sX) (hY₁ : IsNormalVariety ℂ sY₁)
    (hY₂ : IsNormalVariety ℂ sY₂) (hb₁ : RationalMap.IsBirationalContractionOver π π₁ φ₁)
    (hb₂ : RationalMap.IsBirationalContractionOver π π₂ φ₂)
    (hexc : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional φ₁ P ↔ Mori.RationalMap.IsExceptional φ₂ P) :
    ∃ χ : Y₁.RationalMap Y₂, φ₁.comp χ = φ₂ ∧ RationalMap.IsSmallBirationalMapOver π₁ π₂ χ ∧
      ∀ D : RDivisor X, Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor φ₁ D) =
        Mori.RationalMap.transformDivisor φ₂ D := by
  classical
  have hbir := hb₁.isBirational
  have hinv := hbir.isInverse_inverse
  haveI : hbir.inverse.IsDominant := RationalMap.isDominant_of_isInverse_right hinv
  have hχ : φ₁.comp (hbir.inverse.comp φ₂) = φ₂ := by
    rw [← Scheme.RationalMap.comp_assoc]
    exact Scheme.RationalMap.comp_eq_self_of_eq_id φ₂
      (RationalMap.comp_eq_id_of_isInverse hinv)
  obtain ⟨hsm, hpush⟩ :=
    RationalMap.IsBirationalContractionOver.isSmallBirationalMapOver_of_isExceptional_iff hX hY₁
      hY₂ hb₁ hb₂ hexc hχ
  exact ⟨_, hχ, hsm, hpush⟩

/-- A restriction is a restriction of an `ℝ`-Cartier divisor. -/
private theorem isCartierCombination_of_isRestriction_source {X S : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X}
    {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, -, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩

end Pair

section Step

/-- **Two models with matching data agree near the image of `T`.** -/
private theorem step4 {m : ℕ} {U X Y₁ Y₂ : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)} {sY₁ : Y₁ ⟶ Spec (.of ℂ)} {sY₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType sY₁] [Y₁.IsSeparated]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType sY₂] [Y₂.IsSeparated]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ : π ≫ sU = sX) (hπ₁ : π₁ ≫ sU = sY₁)
    (hπ₂ : π₂ ≫ sU = sY₂) (hY₁ : Fourfold.IsQFactorial sY₁) (hY₂ : Fourfold.IsQFactorial sY₂)
    {K : Divisor X} {Θ₁ Θ₂ : RDivisor X}
    (hΔ₁ : IsPurelyLogTerminal sX Θ₁) (hΔ₂ : IsPurelyLogTerminal sX Θ₂)
    {S : Mori.PrimeDivisor X} (hS₁ : DivisorWithCoeffs.roundDown Θ₁ = Finsupp.single S 1)
    (hS₂ : DivisorWithCoeffs.roundDown Θ₂ = Finsupp.single S 1)
    {φ₁ : X.RationalMap Y₁} {φ₂ : X.RationalMap Y₂} [φ₁.IsDominant]
    (hφ₁ : RationalMap.IsLogCanonicalModel sX sY₁ π π₁ (m + 1) K Θ₁ φ₁)
    (hφ₂ : RationalMap.IsLogCanonicalModel sX sY₂ π π₂ (m + 1) K Θ₂ φ₂)
    (hexc : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional φ₁ P ↔ Mori.RationalMap.IsExceptional φ₂ P)
    [IsIntegral S.idealSheaf.subscheme]
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT₁ : Mori.RationalMap.transformPrimeDivisor φ₁ S = some T₁)
    (hT₂ : Mori.RationalMap.transformPrimeDivisor φ₂ S = some T₂)
    [IsIntegral T₁.idealSheaf.subscheme] [IsLocallyNoetherian T₁.idealSheaf.subscheme]
    [CompactSpace T₁.idealSheaf.subscheme] [IsNormal T₁.idealSheaf.subscheme]
    [IsIntegral T₂.idealSheaf.subscheme] [IsLocallyNoetherian T₂.idealSheaf.subscheme]
    [CompactSpace T₂.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    {Φ₁ : RDivisor T₁.idealSheaf.subscheme} {Φ₂ : RDivisor T₂.idealSheaf.subscheme}
    (hΦ₁ : RDivisor.IsFormIndependentDifferent sY₁ T₁.idealSheaf.subschemeι T₁ m 0 Φ₁)
    (hΦ₂ : RDivisor.IsFormIndependentDifferent sY₂ T₂.idealSheaf.subschemeι T₂ m 0 Φ₂)
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : RationalMap.inducedMap φ₂ hT₂ = (RationalMap.inducedMap φ₁ hT₁).compHom e.hom)
    (hex₁ : ∀ P, ∃ Q,
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ₁ hT₁) Q = some P)
    (hΦm : ∀ Q,
      (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ₁ hT₁) Q).elim 0
        Φ₁.coeff =
      (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ₂ hT₂) Q).elim 0
        Φ₂.coeff)
    (hRm : ∀ B : Mori.PrimeDivisor X, B ≠ S → (Θ₁.coeff B ≠ 0 ∨ Θ₂.coeff B ≠ 0) →
      ∃ (R₁ : RDivisor T₁.idealSheaf.subscheme) (R₂ : RDivisor T₂.idealSheaf.subscheme),
        RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
          (Mori.RationalMap.transformDivisor φ₁ (Finsupp.single B 1)) R₁ ∧
        RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂
          (Mori.RationalMap.transformDivisor φ₂ (Finsupp.single B 1)) R₂ ∧
        ∀ Q, (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ₁ hT₁) Q).elim 0
            R₁.coeff =
          (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ₂ hT₂) Q).elim 0
            R₂.coeff) :
    ∃ χ : Y₁.RationalMap Y₂, φ₁.comp χ = φ₂ ∧ Mori.RationalMap.IsIsoNear χ T₁.support := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ₁.isNormalVariety
  obtain ⟨-, hY₁n, -, -, -⟩ := model_data hUn hUp hπ hπ₁ hφ₁
  obtain ⟨-, hY₂n, -, -, -⟩ := model_data hUn hUp hπ hπ₂ hφ₂
  have hbc₁ := hφ₁.isBirationalContractionOver
  have hbc₂ := hφ₂.isBirationalContractionOver
  obtain ⟨χ, hχφ, hχ, hpush⟩ := exists_chi hXn hY₁n hY₂n hbc₁ hbc₂ hexc
  have hχT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂ := by
    refine transformPrimeDivisor_eq_some_of_single χ ?_
    have := hpush (Finsupp.single S (1 : ℝ))
    rwa [Mori.RationalMap.transformDivisor_single_of_eq_some hT₁,
      Mori.RationalMap.transformDivisor_single_of_eq_some hT₂] at this
  refine ⟨χ, hχφ, ?_⟩
  have hφk₁ : MMP.Flips.RationalMap.IsOver sX sY₁ φ₁ := by
    have := isOver_comp_hom' hbc₁.isOver sU
    rwa [hπ, hπ₁] at this
  obtain ⟨hτ₁bir, hcomp⟩ :=
    RationalMap.isBirational_inducedMap hXn.1 hY₁n hbc₁.isBirational hφk₁ hT₁
  have h'' : Mori.RationalMap.transformPrimeDivisor (φ₁.comp χ) S = some T₂ := by
    rw [hχφ]; exact hT₂
  obtain ⟨hdom, hcompeq⟩ := hcomp hχT h''
  haveI := hdom
  have hcompeq' : RationalMap.inducedMap (φ₁.comp χ) h'' =
      (RationalMap.inducedMap φ₁ hT₁).comp (RationalMap.inducedMap χ hχT) := hcompeq
  have hτ₂ : RationalMap.inducedMap φ₂ hT₂ =
      (RationalMap.inducedMap φ₁ hT₁).comp (RationalMap.inducedMap χ hχT) :=
    (inducedMap_congr hχφ h'' hT₂).symm.trans hcompeq'
  have hτ₂' : RationalMap.inducedMap φ₂ hT₂ =
      (RationalMap.inducedMap φ₁ hT₁).comp e.hom.toRationalMap := by
    rw [he]; exact (Scheme.RationalMap.comp_toRationalMap _ _).symm
  have hinv := hτ₁bir.isInverse_inverse
  have he' : RationalMap.inducedMap χ hχT = e.hom.toRationalMap :=
    RationalMap.comp_left_cancel hinv _ _ (hτ₂.symm.trans hτ₂')
  haveI : T₁.idealSheaf.subscheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from T₁.idealSheaf.subschemeι]; infer_instance⟩
  haveI : T₂.idealSheaf.subscheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from T₂.idealSheaf.subschemeι]; infer_instance⟩
  have hσΦ : Mori.RationalMap.transformDivisor e.inv.toRationalMap Φ₂ = Φ₁ :=
    transformDivisor_inv_eq_of_data _ e hex₁ Φ₁ Φ₂ (fun Q => by rw [← he]; exact hΦm Q)
  have hP₁ : Set.range T₁.idealSheaf.subschemeι.base = (T₁.support : Set Y₁) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hP₂ : Set.range T₂.idealSheaf.subschemeι.base = (T₂.support : Set Y₂) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hσB : ∀ B : Mori.PrimeDivisor X, B ≠ S → (Θ₁.coeff B ≠ 0 ∨ Θ₂.coeff B ≠ 0) →
      ∀ (G₁ : RDivisor T₁.idealSheaf.subscheme) (G₂ : RDivisor T₂.idealSheaf.subscheme),
        RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
          (Mori.RationalMap.transformDivisor φ₁ (Finsupp.single B 1)) G₁ →
        RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂
          (Mori.RationalMap.transformDivisor φ₂ (Finsupp.single B 1)) G₂ →
        Mori.RationalMap.transformDivisor e.inv.toRationalMap G₂ = G₁ := by
    intro B hBS hB G₁ G₂ hG₁ hG₂
    obtain ⟨R₁, R₂, hR₁, hR₂, hRm'⟩ := hRm B hBS hB
    have u₁ : G₁ = R₁ := (RDivisor.existsUnique_isRestriction T₁.idealSheaf.subschemeι T₁ hP₁ _
      (isCartierCombination_of_isRestriction_source hG₁)
      (coeff_eq_zero_of_isRestriction' hG₁)).unique hG₁ hR₁
    have u₂ : G₂ = R₂ := (RDivisor.existsUnique_isRestriction T₂.idealSheaf.subschemeι T₂ hP₂ _
      (isCartierCombination_of_isRestriction_source hG₂)
      (coeff_eq_zero_of_isRestriction' hG₂)).unique hG₂ hR₂
    rw [u₁, u₂]
    exact transformDivisor_inv_eq_of_data _ e hex₁ R₁ R₂ (fun Q => by rw [← he]; exact hRm' Q)
  exact RationalMap.IsLogCanonicalModel.isIsoNear_of_isSmallBirationalMapOver hUn hUp hπ hπ₁ hπ₂
    hY₁ hY₂ hΔ₁ hΔ₂ hS₁ hS₂ hφ₁ hφ₂ hT₁ hT₂ hΦ₁ hΦ₂ hχφ hχ hχT e he'.symm hσΦ hσB

end Step

section Main

/-- `φ_j ∘ φ_i⁻¹` is an isomorphism near `φ_i_* T`. -/
private abbrev IsoNearAt {ι : Type} {X : Scheme.{0}} [IsIntegral X] {Y : ι → Scheme.{0}}
    [∀ i, IsIntegral (Y i)] (φ : ∀ i, X.RationalMap (Y i)) [∀ i, (φ i).IsDominant]
    (T : Mori.PrimeDivisor X) (i j : ι) : Prop :=
  ∃ (Tᵢ : Mori.PrimeDivisor (Y i)) (χ : (Y i).RationalMap (Y j)),
    Mori.RationalMap.transformPrimeDivisor (φ i) T = some Tᵢ ∧ (φ i).comp χ = φ j ∧
      Mori.RationalMap.IsIsoNear χ Tᵢ.support

/-- The statement of the theorem for a family indexed by an infinite type. -/
private theorem main_aux {n : ℕ} (hn : 1 ≤ n) (hE : FinitenessOfModels (n - 1))
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hdim : topologicalKrullDim X = n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {T : Mori.PrimeDivisor X}
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [CompactSpace T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    [LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sX)]
    {a : ℚ} (ha : 0 < a) {H : Divisor X} (hH₀ : 0 ≤ H) (hH : IsRelativelyAmpleCartier π H)
    (hHT : H.coeff T = 0)
    {Δ : QDivisor X} (hΔ : IsLogSmooth sX (QDivisor.toRDivisor Δ))
    (hΔT : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δ) = Finsupp.single T 1)
    (hΔterm : ∃ Ψ : RDivisor T.idealSheaf.subscheme,
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (QDivisor.toRDivisor Δ - Finsupp.single T 1) Ψ ∧
      IsTerminalPair (T.idealSheaf.subschemeι ≫ sX) Ψ)
    {β : ℝ} (hβ : 0 < β) {ι : Type} [Infinite ι]
    {Θ : ι → RDivisor X}
    (hΘsupp : ∀ i, (Θ i - Finsupp.single T 1).support =
      (QDivisor.toRDivisor Δ - Finsupp.single T 1).support)
    (hΘβ : ∀ i, ∀ P ∈ (Θ i - Finsupp.single T 1).support,
      β ≤ (Θ i - Finsupp.single T 1).coeff P)
    (hΘA : ∀ i, (a : ℝ) • Divisor.toRDivisor H ≤ Θ i - Finsupp.single T 1)
    (hΘΔ : ∀ i, Θ i - Finsupp.single T 1 ≤ QDivisor.toRDivisor Δ - Finsupp.single T 1)
    {Y : ι → Scheme.{0}} {sY : ∀ i, Y i ⟶ Spec (.of ℂ)} [∀ i, IsIntegral (Y i)]
    [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    {πY : ∀ i, Y i ⟶ U} (hπY : ∀ i, πY i ≫ sU = sY i) {K : Divisor X}
    {φ : ∀ i, X.RationalMap (Y i)} [∀ i, (φ i).IsDominant]
    (hφ : ∀ i, RationalMap.IsLogCanonicalModel sX (sY i) π (πY i) n K (Θ i) (φ i))
    (hY : ∀ i, Fourfold.IsQFactorial (sY i))
    (hφT : ∀ i, Mori.RationalMap.transformPrimeDivisor (φ i) T ≠ none)
    (hexc : ∀ i j, ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional (φ i) P ↔ Mori.RationalMap.IsExceptional (φ j) P) :
    ∃ i j, i ≠ j ∧ IsoNearAt φ T i j ∧ IsoNearAt φ T j i := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE' : FinitenessOfModels m := by simpa using hE
  set D : RDivisor X := QDivisor.toRDivisor Δ with hDdef
  have hXn : IsNormalVariety ℂ sX := hΔ.isLogPair.isNormalVariety
  have hXv : Mori.IsVariety ℂ sX := hXn.1
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  have hsm : IsSmoothScheme sX := hΔ.isSmoothScheme
  have hcartAll : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  have hrange : Set.range T.idealSheaf.subschemeι.base = (T.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨Θp, hΘp, hΘpterm⟩ := hΔterm
  have hD1 : D.coeff T = 1 := by
    have h0 := coeff_eq_zero_of_isRestriction' hΘp
    rw [coeff_sub_single_self] at h0
    linarith
  obtain ⟨-, hDc⟩ := coeff_of_roundDown_eq_single hΔT
  have hDlt : ∀ P, P ≠ T → D.coeff P < 1 := fun P hP => (hDc P hP).2
  have hΘpc := coeff_restriction_lt_one hΔ hΔT hD1 hΘp
  obtain ⟨c, hc0, hc1, hΘpc'⟩ := exists_bound_lt_one Θp (fun Q => (hΘpc Q).2)
  have hdimT : topologicalKrullDim T.idealSheaf.subscheme = m :=
    AlgebraicGeometry.PrimeDivisor.topologicalKrullDim_idealSheaf_subscheme_eq sX hdim T
  have hTn : IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sX) := by
    refine ⟨?_, inferInstance⟩
    haveI := hXv
    haveI : IsSeparated (T.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : QuasiCompact (T.idealSheaf.subschemeι ≫ sX) := inferInstance
    exact ⟨⟩
  obtain ⟨KT, hKT⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety _ hTn hdimT
  haveI : IsNormal U := hUn.2
  haveI : LocallyOfFiniteType sU := hUn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsProper π := hπ.isProper
  set A : RDivisor X := (a : ℝ) • Divisor.toRDivisor H with hAdef
  have hH0' : ∀ P, 0 ≤ H.coeff P := fun P => by simpa [DivisorWithCoeffs.coeff_apply] using hH₀ P
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hA0 : 0 ≤ A := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.mp ?_
    intro P
    rw [hAdef, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    exact mul_nonneg haR.le (by exact_mod_cast hH0' P)
  have hAamp : IsRelativelyAmple π A :=
    ⟨1, fun _ => (a : ℝ), fun _ => H, le_rfl, fun _ => haR, fun _ => hH, by rw [hAdef]; simp⟩
  have hAnef : IsRelativelyNef ℂ sX π A := hAamp.isRelativelyNef sX
  have hHgen : ∀ Z : irreducibleComponents T.idealSheaf.subscheme,
      T.idealSheaf.subschemeι (componentGenericPoint T.idealSheaf.subscheme Z) ∉ H.supp := fun Z =>
    MMP.CyclicChartDifferent.map_componentGenericPoint_notMem_supp T.idealSheaf.subschemeι T
      hrange hHT Z
  set HT : Divisor T.idealSheaf.subscheme := H.pullback hH.1 hHgen with hHTdef
  have hpbH : H.IsPullback T.idealSheaf.subschemeι hHgen HT :=
    Divisor.isPullback_pullback hH.1 hHgen
  have hHTc : HT.IsCartier := hpbH.isCartier hH.1
  set Cr : RDivisor T.idealSheaf.subscheme := (a : ℝ) • Divisor.toRDivisor HT with hCrdef
  have hCr : RDivisor.IsRestriction T.idealSheaf.subschemeι T A Cr :=
    ⟨1, fun _ => (a : ℝ), fun _ => H, fun _ => HT, fun _ => hH.1, fun _ => hHT,
      by rw [hAdef]; simp, fun _ => ⟨hHgen, hpbH⟩, by rw [hCrdef]; simp⟩
  have hcartQ : ∀ (D' : RDivisor X), ∀ Q ∈ D'.support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor X)) :=
    fun D' Q _ => ⟨1, one_pos, by simpa using hcartAll _⟩
  have hCr0 : 0 ≤ Cr :=
    ((RDivisor.isCartierCombination_and_isRestriction_nonneg T.idealSheaf.subschemeι T hrange _
      hA0 (coeff_eq_zero_of_isRestriction' hCr) (hcartQ _)).2 Cr hCr).1
  let C : QDivisor T.idealSheaf.subscheme := a • Divisor.toQDivisor HT
  have hCR : QDivisor.toRDivisor C = Cr := by
    refine Finsupp.ext fun Q => ?_
    change ((C.coeff Q : ℚ) : ℝ) = Cr.coeff Q
    simp [C, hCrdef, DivisorWithCoeffs.coeff_smul]
  have hCeff : C.IsEffective := by
    intro Q
    have h0 : (0 : ℝ) ≤ ((C.coeff Q : ℚ) : ℝ) := by
      have : ((C.coeff Q : ℚ) : ℝ) = Cr.coeff Q := by
        rw [← QDivisor.coeff_toRDivisor, hCR]
      rw [this]; exact hCr0 Q
    exact_mod_cast h0
  have hCq : C.IsQCartier := by
    refine ⟨(a.den : ℤ), by exact_mod_cast a.den_pos.ne', ⟨a.num • HT, ?_, hHTc.zsmul _⟩⟩
    refine Finsupp.ext fun Q => ?_
    change (((a.num • HT).coeff Q : ℤ) : ℚ) = ((a.den : ℤ) • C).coeff Q
    simp [C, DivisorWithCoeffs.coeff_smul]
    rw [← mul_assoc, Rat.den_mul_eq_num]
  haveI hUsep0 : IsSeparated (U ↘ ⊤_ Scheme) := by
    haveI := hUn.1.toIsSeparated
    rw [show (U ↘ ⊤_ Scheme) = sU ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : U.IsSeparated := ⟨hUsep0⟩
  have hπT : IsGrothendieckProjective (T.idealSheaf.subschemeι ≫ π) :=
    Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
      inferInstance hπ
  have hπTU : (T.idealSheaf.subschemeι ≫ π) ≫ sU = T.idealSheaf.subschemeι ≫ sX := by
    rw [Category.assoc, hπU]
  have hCa : IsRelativelyAmple (T.idealSheaf.subschemeι ≫ π) (QDivisor.toRDivisor C) :=
    ⟨1, fun _ => (a : ℝ), fun _ => HT, le_rfl, fun _ => haR,
      fun _ => IsRelativelyAmpleCartier.pullback_of_isClosedImmersion T.idealSheaf.subschemeι π hH
        hHgen, by rw [hCR, hCrdef]; simp⟩
  have hbdΘ : ∀ i, IsBoundary (Θ i) := fun i => (hφ i).isLogCanonical.1.isBoundary
  have hΘfacts := fun i => theta_facts (a := (a : ℝ)) haR hH₀ hHT hD1 hDlt
    (fun P => hbdΘ i P) (hΘsupp i) (hΘA i) (hΘΔ i)
  have hΘ0T : ∀ i, DivisorWithCoeffs.roundDown (Θ i) = Finsupp.single T 1 := fun i =>
    roundDown_eq_single_of_coeff (hΘfacts i).1
      (fun P hP => ⟨((hΘfacts i).2.1 P hP).1, ((hΘfacts i).2.1 P hP).2.2⟩)
  have hlp : ∀ i, IsLogPair sX (Θ i) := fun i => by
    obtain ⟨⟨hXn', hbd⟩, hK, hKΔ, -⟩ := (hφ i).isLogCanonical
    exact ⟨hXn', fun P => (hbd P).1, m + 1, K, hK, hKΔ⟩
  have hΘ0 : ∀ i, IsLogSmooth sX (Θ i) := fun i =>
    isLogSmooth_of_support hΔ (hlp i) (hΘfacts i).2.2
  have hplt : ∀ i, IsPurelyLogTerminal sX (Θ i) := fun i =>
    (hΘ0 i).isPurelyLogTerminal (hbdΘ i) (Or.inr ⟨T, hΘ0T i⟩)
  have hβΘ : ∀ i (B : Mori.PrimeDivisor X), B ≠ T → (Θ i).coeff B ≠ 0 →
      β ≤ (Θ i).coeff B := by
    intro i B hBT hB0
    have h1 : B ∈ (Θ i - Finsupp.single T (1 : ℝ)).support := by
      refine Finsupp.mem_support_iff.mpr ?_
      show (Θ i - Finsupp.single T (1 : ℝ)).coeff B ≠ 0
      rw [coeff_sub_single_ne _ hBT]; exact hB0
    have := hΘβ i B h1
    rwa [coeff_sub_single_ne _ hBT] at this
  have hYv : ∀ i, Mori.IsVariety ℂ (sY i) := fun i =>
    (hφ i).isQuasiProjectiveVariety_target.toIsVariety
  haveI : ∀ i, LocallyOfFiniteType (sY i) := fun i => (hYv i).toLocallyOfFiniteType
  haveI : ∀ i, QuasiCompact (sY i) := fun i => (hYv i).toQuasiCompact
  haveI : ∀ i, CompactSpace (Y i) := fun i => QuasiCompact.compactSpace_of_compactSpace (sY i)
  haveI : ∀ i, (Y i).IsSeparated := fun i =>
    MMP.Mori.IsNormalVariety.isSeparated ⟨hYv i, inferInstance⟩
  have key := fun i : ι => perIndex hUn hUp hπ hπU hD1 hA0 hAnef hCr hΘp hΘpterm hKT hc0 hc1
    hβ hΘpc' (hΘ0 i) (hΘ0T i) (hΘΔ i) (hΘA i) (hΘfacts i).2.2 (hβΘ i) (hπY i) (hY i) (hφ i)
    (hφT i)
  choose Ti hTi h1 h2 h3 h4 Ξ hΞ hCrΞ hklt hwk hbc hΦex hRex using key
  haveI : ∀ i, IsIntegral (Ti i).idealSheaf.subscheme := h1
  haveI : ∀ i, IsLocallyNoetherian (Ti i).idealSheaf.subscheme := h2
  haveI : ∀ i, CompactSpace (Ti i).idealSheaf.subscheme := h3
  haveI : ∀ i, IsNormal (Ti i).idealSheaf.subscheme := h4
  haveI : Nonempty ι := Infinite.nonempty ι
  have hΘ₀ : IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sX) m KT
      (Ξ (Classical.arbitrary ι)) := hklt _
  set 𝒯 : Finset (Mori.PrimeDivisor T.idealSheaf.subscheme) := Θp.support with h𝒯
  let e𝒯 := 𝒯.equivFin
  let Dv : Fin 𝒯.card → QDivisor T.idealSheaf.subscheme := fun i =>
    Finsupp.single (e𝒯.symm i : Mori.PrimeDivisor T.idealSheaf.subscheme) 1
  let V : Set (RDivisor T.idealSheaf.subscheme) := Set.range fun t : Fin 𝒯.card → ℝ =>
    QDivisor.toRDivisor (0 : QDivisor T.idealSheaf.subscheme) +
      ∑ i, t i • QDivisor.toRDivisor (Dv i)
  have hV : RDivisor.IsRationalAffineSubspace V := ⟨𝒯.card, 0, Dv, rfl⟩
  have hDv : ∀ Q : Mori.PrimeDivisor T.idealSheaf.subscheme,
      QDivisor.toRDivisor (Finsupp.single Q (1 : ℚ) : QDivisor T.idealSheaf.subscheme) =
        Finsupp.single Q (1 : ℝ) := fun Q => by
    simp [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
      DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
  have hmemV : ∀ B : RDivisor T.idealSheaf.subscheme, (∀ Q, Q ∉ 𝒯 → B.coeff Q = 0) → B ∈ V := by
    intro B hB
    have hBeq : B = ∑ Q ∈ 𝒯, Finsupp.single Q (B.coeff Q) := by
      conv_lhs => rw [← Finsupp.sum_single B]
      refine Finsupp.sum_of_support_subset B (fun Q hQ => ?_) _
        (fun _ _ => Finsupp.single_zero _)
      by_contra hQ'
      exact (Finsupp.mem_support_iff.mp hQ) (hB Q hQ')
    refine ⟨fun i => B.coeff (e𝒯.symm i), ?_⟩
    have hterm : ∀ i : Fin 𝒯.card, B.coeff (e𝒯.symm i) • QDivisor.toRDivisor (Dv i) =
        Finsupp.single (e𝒯.symm i : Mori.PrimeDivisor T.idealSheaf.subscheme)
          (B.coeff (e𝒯.symm i)) := fun i => by
      change B.coeff (e𝒯.symm i) • QDivisor.toRDivisor
        (Finsupp.single (e𝒯.symm i : Mori.PrimeDivisor T.idealSheaf.subscheme) (1 : ℚ)) = _
      rw [hDv, Finsupp.smul_single, smul_eq_mul, mul_one]
    show QDivisor.toRDivisor (0 : QDivisor T.idealSheaf.subscheme) +
      ∑ i, B.coeff (e𝒯.symm i) • QDivisor.toRDivisor (Dv i) = B
    rw [map_zero, zero_add, Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Equiv.sum_comp e𝒯.symm (fun x : ↥𝒯 =>
      Finsupp.single (x : Mori.PrimeDivisor T.idealSheaf.subscheme) (B.coeff x)),
      Finset.sum_coe_sort 𝒯 (fun Q => Finsupp.single Q (B.coeff Q))]
    exact hBeq.symm
  have hB0 : ∀ i, 0 ≤ Ξ i - Cr := fun i => sub_nonneg.mpr (hCrΞ i)
  have hBV : ∀ i, Ξ i - Cr ∈ V := fun i => hmemV _ (fun Q hQ => by
    have hQ0 : Θp.coeff Q = 0 := by
      by_contra h
      exact hQ (Finsupp.mem_support_iff.mpr h)
    have h1 := (hΞ i Q).2
    have h2 := (hΞ i Q).1
    have h3 : 0 ≤ Cr.coeff Q := hCr0 Q
    have h4 : Cr.coeff Q ≤ (Ξ i).coeff Q := hCrΞ i Q
    rw [hQ0] at h1
    rw [DivisorWithCoeffs.coeff_sub]
    linarith)
  obtain ⟨l, Z, πZ, ψ, hψ, hmain⟩ :=
    FinitenessOfModels.exists_eq_compHom_of_isRelativelyAmple hE' hUn hUp hdimT hπT hπTU hV hΘ₀
      hCeff hCq hCa
  have hweak' : ∀ i, RationalMap.IsWeakLogCanonicalModel (T.idealSheaf.subschemeι ≫ sX)
      ((Ti i).idealSheaf.subschemeι ≫ sY i) (T.idealSheaf.subschemeι ≫ π)
      ((Ti i).idealSheaf.subschemeι ≫ πY i) m KT (QDivisor.toRDivisor C + (Ξ i - Cr))
      (RationalMap.inducedMap (φ i) (hTi i)) := fun i => by
    have e : QDivisor.toRDivisor C + (Ξ i - Cr) = Ξ i := by rw [hCR]; abel
    rw [e]; exact hwk i
  have hE2 : ∀ i, ∃ (j : Fin l) (ξ : Z j ≅ (Ti i).idealSheaf.subscheme),
      RationalMap.inducedMap (φ i) (hTi i) = (ψ j).compHom ξ.hom := fun i =>
    hmain (Ξ i - Cr) (hBV i) (hB0 i) _ _ _ _ (by rw [Category.assoc, hπY i]) (hweak' i)
  choose jj ξ hξ using hE2
  obtain ⟨j0, hj0⟩ := Finite.exists_infinite_fiber jj
  have hs : (jj ⁻¹' {j0}).Infinite := Set.infinite_coe_iff.mp hj0
  set 𝒮 : Finset (Mori.PrimeDivisor X) := (D - Finsupp.single T (1 : ℝ)).support with h𝒮
  have h𝒮mem : ∀ B : ↥𝒮, B.1 ≠ T ∧ D.coeff B.1 ≠ 0 := fun B => by
    have := Finsupp.mem_support_iff.mp B.2
    change (D - Finsupp.single T (1 : ℝ)).coeff B.1 ≠ 0 at this
    by_cases hBT : B.1 = T
    · exfalso; apply this; rw [hBT, coeff_sub_single_self, hD1]; norm_num
    · rw [coeff_sub_single_ne _ hBT] at this; exact ⟨hBT, this⟩
  choose R hR hRp using fun i (B : ↥𝒮) => hRex i B.1 (h𝒮mem B).1 (h𝒮mem B).2
  choose Φ hΦ hΦp using hΦex
  have hXvar := hXv
  have hexτ : ∀ i (P : Mori.PrimeDivisor (Ti i).idealSheaf.subscheme), ∃ Q,
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q =
        some P := fun i P => (tau_facts hXv (hYv i) (hTi i) (hbc i)).2.1 P
  have huniq : ∀ i {Q Q' : Mori.PrimeDivisor T.idealSheaf.subscheme}
      {P : Mori.PrimeDivisor (Ti i).idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q =
        some P →
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q' =
        some P → Q' = Q := fun i Q Q' P h h' =>
    (tau_facts hXv (hYv i) (hTi i) (hbc i)).2.2 h h'
  have hzero : ∀ i (G : RDivisor (Ti i).idealSheaf.subscheme),
      (∀ P, G.coeff P ≠ 0 → ∃ Q,
        Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q =
          some P ∧ Θp.coeff Q ≠ 0) →
      ∀ Q, Θp.coeff Q = 0 →
        (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q).elim 0
          G.coeff = 0 := by
    intro i G hG Q hQ
    rcases hP : Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i))
        Q with _ | P
    · rfl
    · show G.coeff P = 0
      by_contra hne
      obtain ⟨Q', hQ', hΘQ'⟩ := hG P hne
      have := huniq i hP hQ'
      rw [this] at hΘQ'
      exact hΘQ' hQ
  have hmemElim : ∀ i (G : RDivisor (Ti i).idealSheaf.subscheme),
      (∀ P, G.coeff P ∈ coeffSetOf c β) → ∀ Q,
      (Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q).elim 0
        G.coeff ∈ coeffSetOf c β := by
    intro i G hG Q
    rcases Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i)) Q with
      _ | P
    · exact zero_mem_coeffSetOf c β
    · exact hG P
  obtain ⟨dd, hdd⟩ : ∃ dd : ι → (Option ↥𝒮 × ↥Θp.support → ℝ), ∀ i x, dd i x =
      Option.elim x.1
        ((Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i))
          x.2.1).elim 0 (Φ i).coeff)
        (fun B => (Mori.RationalMap.transformPrimeDivisor
          (RationalMap.inducedMap (φ i) (hTi i)) x.2.1).elim 0 (R i B).coeff) :=
    ⟨fun i x => Option.elim x.1
        ((Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap (φ i) (hTi i))
          x.2.1).elim 0 (Φ i).coeff)
        (fun B => (Mori.RationalMap.transformPrimeDivisor
          (RationalMap.inducedMap (φ i) (hTi i)) x.2.1).elim 0 (R i B).coeff),
      fun _ _ => rfl⟩
  have hddmem : ∀ i x, dd i x ∈ coeffSetOf c β := by
    intro i x
    rw [hdd]
    rcases hx : x.1 with _ | B
    · exact hmemElim i _ (fun P => (hΦp i P).1) _
    · exact hmemElim i _ (fun P => (hRp i B P).1) _
  haveI : Finite (Option ↥𝒮 × ↥Θp.support) := inferInstance
  have hfinset : (Set.pi (Set.univ : Set (Option ↥𝒮 × ↥Θp.support))
      (fun _ => coeffSetOf c β)).Finite := Set.Finite.pi (fun _ => coeffSetOf_finite c β)
  obtain ⟨i, hi, i', hi', hne, heq⟩ := hs.exists_ne_map_eq_of_mapsTo (f := dd)
    (t := Set.pi Set.univ fun _ => coeffSetOf c β)
    (fun i _ => by
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      exact fun x => hddmem i x) hfinset
  have pair : ∀ i i', jj i = j0 → jj i' = j0 → dd i = dd i' → IsoNearAt φ T i i' := by
    intro i i' hi hi' hd
    obtain ⟨e, he⟩ := exists_iso_comp_of_eq ψ (hi.trans hi'.symm) (ξ i) (ξ i') (hξ i) (hξ i')
    have hΦm : ∀ Q, (Mori.RationalMap.transformPrimeDivisor
        (RationalMap.inducedMap (φ i) (hTi i)) Q).elim 0 (Φ i).coeff =
        (Mori.RationalMap.transformPrimeDivisor
          (RationalMap.inducedMap (φ i') (hTi i')) Q).elim 0 (Φ i').coeff := by
      intro Q
      by_cases hQ : Q ∈ Θp.support
      · have := congrFun hd (none, ⟨Q, hQ⟩)
        rw [hdd, hdd] at this
        exact this
      · have hQ0 : Θp.coeff Q = 0 := by
          by_contra h
          exact hQ (Finsupp.mem_support_iff.mpr h)
        rw [hzero i _ (fun P hP => (hΦp i P).2 hP) Q hQ0,
          hzero i' _ (fun P hP => (hΦp i' P).2 hP) Q hQ0]
    have hRm : ∀ B : Mori.PrimeDivisor X, B ≠ T →
        ((Θ i).coeff B ≠ 0 ∨ (Θ i').coeff B ≠ 0) →
        ∃ (R₁ : RDivisor (Ti i).idealSheaf.subscheme) (R₂ : RDivisor (Ti i').idealSheaf.subscheme),
          RDivisor.IsRestriction (Ti i).idealSheaf.subschemeι (Ti i)
            (Mori.RationalMap.transformDivisor (φ i) (Finsupp.single B 1)) R₁ ∧
          RDivisor.IsRestriction (Ti i').idealSheaf.subschemeι (Ti i')
            (Mori.RationalMap.transformDivisor (φ i') (Finsupp.single B 1)) R₂ ∧
          ∀ Q, (Mori.RationalMap.transformPrimeDivisor
              (RationalMap.inducedMap (φ i) (hTi i)) Q).elim 0 R₁.coeff =
            (Mori.RationalMap.transformPrimeDivisor
              (RationalMap.inducedMap (φ i') (hTi i')) Q).elim 0 R₂.coeff := by
      intro B hBT hB
      have hDB : D.coeff B ≠ 0 := by
        rcases hB with hB | hB
        · exact ((hΘfacts i).2.2 B).1 hB
        · exact ((hΘfacts i').2.2 B).1 hB
      have hB𝒮 : B ∈ 𝒮 := by
        refine Finsupp.mem_support_iff.mpr ?_
        show (D - Finsupp.single T (1 : ℝ)).coeff B ≠ 0
        rw [coeff_sub_single_ne _ hBT]; exact hDB
      refine ⟨R i ⟨B, hB𝒮⟩, R i' ⟨B, hB𝒮⟩, hR i ⟨B, hB𝒮⟩, hR i' ⟨B, hB𝒮⟩, fun Q => ?_⟩
      by_cases hQ : Q ∈ Θp.support
      · have := congrFun hd (some ⟨B, hB𝒮⟩, ⟨Q, hQ⟩)
        rw [hdd, hdd] at this
        exact this
      · have hQ0 : Θp.coeff Q = 0 := by
          by_contra h
          exact hQ (Finsupp.mem_support_iff.mpr h)
        rw [hzero i _ (fun P hP => (hRp i ⟨B, hB𝒮⟩ P).2 hP) Q hQ0,
          hzero i' _ (fun P hP => (hRp i' ⟨B, hB𝒮⟩ P).2 hP) Q hQ0]
    obtain ⟨χ, hχφ, hχ⟩ := step4 (m := m) hUn hUp hπU (hπY i) (hπY i') (hY i) (hY i')
      (hplt i) (hplt i') (hΘ0T i) (hΘ0T i') (hφ i) (hφ i') (hexc i i') (hTi i) (hTi i')
      (hΦ i) (hΦ i') e he (hexτ i) hΦm hRm
    exact ⟨Ti i, χ, hTi i, hχφ, hχ⟩
  exact ⟨i, i', hne, pair i i' (by simpa using hi) (by simpa using hi') heq,
    pair i' i (by simpa using hi') (by simpa using hi) heq.symm⟩

end Main

/-- **Finiteness of models in dimension `n - 1` excludes a bad sequence in the terminal setting.**
Suppose finiteness of models holds in dimension `n - 1`, `n ≥ 1`. Let `U` be a normal projective
complex variety, `π : X ⟶ U` projective with `X` smooth of dimension `n`, `T` a prime divisor of
`X`, `a > 0` rational, `H` an effective `π`-ample Cartier divisor not containing `T`, and `Δ⁺` a
`ℚ`-divisor with `(X, Δ⁺)` log smooth, `⌊Δ⁺⌋ = T` and `(T, (Δ⁺ - T)|_T)` terminal. Let `β > 0`, `I`
an infinite set of positive integers and, for `i ∈ I`, `Θ_i` an `ℝ`-divisor with
`Supp (Θ_i - T) = Supp (Δ⁺ - T)`, coefficients of `Θ_i - T` at least `β` at its components and
`aH ≤ Θ_i - T ≤ Δ⁺ - T`, and `φ_i : X ⤏ Y_i` a log canonical model of `K + Θ_i` over `U` with `Y_i`
`ℚ`-factorial and `φ_i_* T ≠ 0`, the `φ_i`-exceptional prime divisors not depending on `i`. Then
there are `i < j` in `I` such that `φ_j ∘ φ_i⁻¹` is an isomorphism near `φ_i_* T`. -/
@[mmp "lem_bsl_bad_contradiction"]
public theorem FinitenessOfModels.exists_isIsoNear_of_isLogCanonicalModel {n : ℕ} (hn : 1 ≤ n)
    (hE : FinitenessOfModels (n - 1)) {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hdim : topologicalKrullDim X = n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {T : Mori.PrimeDivisor X}
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [CompactSpace T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    [LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sX)]
    {a : ℚ} (ha : 0 < a) {H : Divisor X} (hH₀ : 0 ≤ H) (hH : IsRelativelyAmpleCartier π H)
    (hHT : H.coeff T = 0)
    {Δ : QDivisor X} (hΔ : IsLogSmooth sX (QDivisor.toRDivisor Δ))
    (hΔT : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δ) = Finsupp.single T 1)
    (hΔterm : ∃ Ψ : RDivisor T.idealSheaf.subscheme,
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (QDivisor.toRDivisor Δ - Finsupp.single T 1) Ψ ∧
      IsTerminalPair (T.idealSheaf.subschemeι ≫ sX) Ψ)
    {β : ℝ} (hβ : 0 < β) {I : Set ℕ} (hI : I.Infinite) (hI₀ : ∀ i ∈ I, 0 < i)
    {Θ : ℕ → RDivisor X}
    (hΘsupp : ∀ i ∈ I, (Θ i - Finsupp.single T 1).support =
      (QDivisor.toRDivisor Δ - Finsupp.single T 1).support)
    (hΘβ : ∀ i ∈ I, ∀ P ∈ (Θ i - Finsupp.single T 1).support,
      β ≤ (Θ i - Finsupp.single T 1).coeff P)
    (hΘA : ∀ i ∈ I, (a : ℝ) • Divisor.toRDivisor H ≤ Θ i - Finsupp.single T 1)
    (hΘΔ : ∀ i ∈ I, Θ i - Finsupp.single T 1 ≤ QDivisor.toRDivisor Δ - Finsupp.single T 1)
    {Y : ℕ → Scheme.{0}} {sY : ∀ i, Y i ⟶ Spec (.of ℂ)} [∀ i, IsIntegral (Y i)]
    [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    {πY : ∀ i, Y i ⟶ U} (hπY : ∀ i ∈ I, πY i ≫ sU = sY i) {K : Divisor X}
    {φ : ∀ i, X.RationalMap (Y i)} [∀ i, (φ i).IsDominant]
    (hφ : ∀ i ∈ I, RationalMap.IsLogCanonicalModel sX (sY i) π (πY i) n K (Θ i) (φ i))
    (hY : ∀ i ∈ I, Fourfold.IsQFactorial (sY i))
    (hφT : ∀ i ∈ I, Mori.RationalMap.transformPrimeDivisor (φ i) T ≠ none)
    (hexc : ∀ i ∈ I, ∀ j ∈ I, ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional (φ i) P ↔ Mori.RationalMap.IsExceptional (φ j) P) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧ ∃ (Tᵢ : Mori.PrimeDivisor (Y i)) (χ : (Y i).RationalMap (Y j)),
      Mori.RationalMap.transformPrimeDivisor (φ i) T = some Tᵢ ∧ (φ i).comp χ = φ j ∧
      Mori.RationalMap.IsIsoNear χ Tᵢ.support := by
  classical
  haveI : Infinite ↥I := hI.to_subtype
  obtain ⟨i, j, hij, h1, h2⟩ := main_aux (ι := ↥I) hn hE hUn hUp hdim hπ hπU ha hH₀ hH hHT hΔ
    hΔT hΔterm hβ (Θ := fun i => Θ i.1) (fun i => hΘsupp i.1 i.2) (fun i => hΘβ i.1 i.2)
    (fun i => hΘA i.1 i.2) (fun i => hΘΔ i.1 i.2) (Y := fun i => Y i.1)
    (sY := fun i => sY i.1) (πY := fun i => πY i.1) (fun i => hπY i.1 i.2) (K := K)
    (φ := fun i => φ i.1) (fun i => hφ i.1 i.2) (fun i => hY i.1 i.2) (fun i => hφT i.1 i.2)
    (fun i j P => hexc i.1 i.2 j.1 j.2 P)
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i.1, i.2, j.1, j.2, h, h1⟩
  · exact ⟨j.1, j.2, i.1, i.2, h, h2⟩

end MMP.BCHM
