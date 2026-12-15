module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.PrimeDivisorOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.NeZeroAddAmple
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderAmpleDecrease
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderHomogeneous
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderBig
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumCoeffZeroAux
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentIdealMonomialsAux
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction

/-!
# Asymptotic multiplier ideals of movable divisors have no divisorial zeros

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` whose
negative part `N_σ(D)` vanishes, `A` an ample `ℝ`-divisor and `t > 0`. Then the closed subset
`Z = Supp(𝒪_X / 𝒥(‖t D + A‖))` cut out by the asymptotic multiplier ideal `𝒥(‖t D + A‖)` has
codimension at least two in `X`: every irreducible component of `Z` has dimension at most
`dim X - 2`.

## Main results

* `IsSigmaNegativePart.two_le_closedsCodimension_support_asymptoticMultiplierIdeal`: for
  `N_σ(D) = 0`, `A` ample and `t > 0`, `𝒥(‖t D + A‖)` is the ideal sheaf of a closed subscheme of
  codimension at least two.

## Implementation notes

* `𝒥(‖L‖)` is `RDivisor.asymptoticMultiplierIdeal`, recorded by the sections of `𝒥(‖L‖)` over the
  opens of `X` as subsets of `K(X)`. `Supp(𝒪_X / 𝒥(‖L‖))` is `I.support` for the unique
  `AlgebraicGeometry.Scheme.IdealSheafData` `I` whose ideal on every non-empty affine open `U` is
  the set of sections of `𝒥(‖L‖)` over `U`.
* "Every irreducible component of `Z` has dimension `≤ n - 2`" is stated as
  `2 ≤ closedsCodimension Z`: every irreducible closed subset of `Z` has codimension at least two
  in `X`. On a variety of dimension `n`, an irreducible closed subset of dimension `d` has
  codimension `n - d`, and `2 ≤ closedsCodimension Z` is equivalent to every irreducible component
  of `Z` having dimension at most `n - 2`. Unlike a dimension bound `≤ n - 2`,
  `2 ≤ closedsCodimension Z` needs no hypothesis `n ≥ 1`.
* `N_σ(D) = 0` is `RDivisor.IsSigmaNegativePart sX D 0`, a condition including the
  pseudo-effectivity `RDivisor.IsPseudoEffectiveOver sX D` of `D`; pseudo-effectivity of `D` over
  `sX` includes the projectivity of `sX : X ⟶ Spec ℂ`.
* `t` ranges over all real numbers `t > 0`, including every integer `m ≥ 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], V.1
* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Flips (SmoothProperDivisorOver)

/-- A prime divisor `Γ` of a smooth variety `X` over `ℂ` is the divisor `(X, 𝟙_X, Γ)` over `X`. -/
private noncomputable def primeDivisorOver {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] (Γ : PrimeDivisor X) :
    SmoothProperDivisorOver ℂ sX where
  toDivisorOver := DivisorOver.ofPrimeDivisor ℂ ⟨inferInstance, inferInstance⟩ Γ
  isProper := (inferInstance : IsProper (𝟙 X))
  isSmoothVariety := by
    change IsSmoothVariety ℂ (𝟙 X ≫ sX)
    rw [Category.id_comp]
    infer_instance

open scoped Classical in
/-- The order of vanishing of the image in the function field of a nonzero element of the stalk of
the structure sheaf at the generic point of a prime divisor `Γ`, along `(X, 𝟙_X, Γ)`. -/
private theorem orderFunction_primeDivisorOver {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]
    (Γ : PrimeDivisor X) (g : X.functionField) :
    (primeDivisorOver (sX := sX) Γ).toDivisorOver.orderFunction g =
      if g = 0 then ⊤ else ((X.ord g Γ.genericPoint : ℤ) : WithTop ℤ) := by
  classical
  let D := (primeDivisorOver (sX := sX) Γ).toDivisorOver
  haveI : IsIso D.f := (inferInstance : IsIso (𝟙 X))
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isNormal
  haveI := D.isDominant
  haveI : IsIso (D.f.stalkMap D.E.genericPoint) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap D.f _
  unfold MMP.Mori.DivisorOver.orderFunction
  by_cases hg : g = 0
  · simp [hg]
  · simp only [hg, if_false]
    rw [MMP.Positivity.ord_functionFieldMap_of_isIso D.f D.E Γ rfl g]

/-- **No divisorial zeros at a prime divisor.** If `N_σ(D) = 0`, then the generic point of every
prime divisor `Γ` lies outside the cosupport of an ideal sheaf `I` with the sections of
`𝒥(‖t D + A‖)` on every affine open. -/
private theorem genericPoint_notMem_support {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {D A : RDivisor X} (hD : IsSigmaNegativePart sX D 0) (hA : Flips.IsRelativelyAmple sX A)
    {t : ℝ} (ht : 0 < t) (hbig : (t • D + A).IsBigOver sX) {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      (t • D + A).asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (Γ : PrimeDivisor X) : Γ.genericPoint ∉ I.support := by
  classical
  haveI hXv : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  let E := primeDivisorOver (sX := sX) Γ
  haveI : IsIso E.f := (inferInstance : IsIso (𝟙 X))
  have hs : E.toDivisorOver.sigma (t • D + A) = 0 := by
    have h1 := DivisorOver.sigma_add_le_of_isRelativelyAmple E.toDivisorOver (t • D) hA
    have h2 := DivisorOver.sigma_smul E.toDivisorOver hD.isPseudoEffectiveOver ht
    have h3 := hD.ofReal_coeff Γ
    have h4 : (0 : RDivisor X).coeff Γ = 0 := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [h4, ENNReal.ofReal_zero] at h3
    have h5 : E.toDivisorOver.sigma D = 0 := h3.symm
    rw [h2, h5, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  have hao : E.asymptoticOrder (t • D + A) = 0 := by
    have h1 : E.asymptoticOrder (t • D + A) ≤ E.toDivisorOver.asymptoticOrder (t • D + A) :=
      le_iInf₂ fun D' hD' => iInf₂_le D'
        ⟨hD'.1, (qLinearlyEquivalentOver_iff_qLinearlyEquivalent sX _ _).2 hD'.2⟩
    have h2 := DivisorOver.sigma_eq_asymptoticOrder_of_isBigOver E.toDivisorOver hbig
    exact nonpos_iff_eq_zero.mp (h1.trans (h2.symm.le.trans hs.le))
  have hne := hbig.rationalLinearSystemOver_nonempty
  have hord := Flips.SmoothProperDivisorOver.ordIdealSheaf_eq_floor_asymptoticOrder_of_isIso
    E hne hI
  rw [hao] at hord
  simp only [ENNReal.toReal_zero, Int.floor_zero, Int.cast_zero, WithTop.coe_zero] at hord
  intro hmem
  have hx : Order.coheight (E.f E.E.genericPoint) = 1 := Γ.coheight_genericPoint
  have hnonunit : ∀ s ∈ IdealSheafData.stalk I (E.f E.E.genericPoint), ¬ IsUnit s := by
    intro s hs hu
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := E.f E.E.genericPoint) (U := ⊤) trivial
    obtain ⟨f, u, hf, hunit, hsu⟩ :=
      IdealSheafData.exists_mul_germ_eq_of_mem_stalk I ⟨U, hU⟩ hxU hs
    have hgf : IsUnit ((X.presheaf.germ U _ hxU).hom f) := by
      rw [← hsu]
      exact hu.mul hunit
    have h := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hxU).1 hmem
    rw [Scheme.mem_zeroLocus_iff] at h
    exact h f hf ((Scheme.mem_basicOpen X f _ hxU).2 hgf)
  have hge : (1 : WithTop ℤ) ≤ E.toDivisorOver.ordIdealSheaf I := by
    unfold MMP.Mori.DivisorOver.ordIdealSheaf
    haveI : Nonempty (IdealSheafData.stalk I (E.f E.E.genericPoint)) := ⟨⟨0, zero_mem _⟩⟩
    refine le_ciInf fun ⟨s, hs⟩ => ?_
    show (1 : WithTop ℤ) ≤ E.toDivisorOver.orderFunction
      (algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s)
    by_cases h0 : s = 0
    · simp [MMP.Mori.DivisorOver.orderFunction, h0]
    · have hne : algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h0)
      rw [orderFunction_primeDivisorOver Γ, if_neg hne]
      show (1 : WithTop ℤ) ≤ ((X.ord (algebraMap (X.presheaf.stalk (E.f E.E.genericPoint))
        X.functionField s) (E.f E.E.genericPoint) : ℤ) : WithTop ℤ)
      rw [AlgebraicGeometry.Scheme.ord_algebraMap_stalk hx h0]
      have h1 := (MMP.BoundaryComponentIdealMonomials.one_le_ord_iff s).2 (hnonunit s hs)
      haveI : Ring.KrullDimLE 1 (X.presheaf.stalk (E.f E.E.genericPoint)) :=
        krullDimLE_of_coheight_le hx.le
      have h2 := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero h0)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
      rw [← hn] at h1 ⊢
      have : 1 ≤ n := by exact_mod_cast h1
      simp only [ENat.toNat_coe]
      exact_mod_cast this
  rw [hord] at hge
  exact absurd hge (by decide)

/-- **The asymptotic multiplier ideal of a movable divisor has no divisorial zeros.** Let `X` be a
smooth projective variety over `ℂ` with structure morphism `sX`, `D` an `ℝ`-divisor with
`N_σ(D) = 0` (so `D` is pseudo-effective), `A` an ample `ℝ`-divisor and `t > 0`. Then there is an
ideal sheaf `I` of `X` whose ideal on each non-empty affine open `U` is the set of sections of
`𝒥(‖t D + A‖)` over `U`, and the cosupport `Supp(𝒪_X / I)` has codimension at least two in `X`,
so every irreducible component of `Supp(𝒪_X / I)` has dimension at most `dim X - 2`. -/
@[mmp "lem_nud_movable_ideal_cosupport"]
public theorem IsSigmaNegativePart.two_le_closedsCodimension_support_asymptoticMultiplierIdeal
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {D A : RDivisor X} (hD : IsSigmaNegativePart sX D 0)
    (hA : Flips.IsRelativelyAmple sX A) {t : ℝ} (ht : 0 < t) :
    ∃ I : X.IdealSheafData, (∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      (t • D + A).asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U))) ∧
      2 ≤ closedsCodimension I.support := by
  classical
  haveI hXv : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨-, I, hIne, hI⟩ :=
    IsPseudoEffectiveOver.asymptoticMultiplierIdeal_smul_add_exists_idealSheafData_ne_bot
      hD.isPseudoEffectiveOver hA ht.le
  refine ⟨I, hI, ?_⟩
  have hbig : (t • D + A).IsBigOver sX := by
    have hAbig : A.IsBigOver sX := isBigOver_of_isRelativelyAmple sX hD.isPseudoEffectiveOver.1 hA
    have h := IsBigOver.add_of_isPseudoEffectiveOver hAbig (hD.isPseudoEffectiveOver.smul ht)
    rwa [add_comm] at h
  rw [Flips.le_closedsCodimension_iff_le_coheight]
  intro x hx
  by_contra hlt
  have hlt : Order.coheight x < 2 := not_le.mp hlt
  have h01 : Order.coheight x = 0 ∨ Order.coheight x = 1 := by
    generalize Order.coheight x = n at hlt
    induction n using ENat.recTopCoe with
    | top => simp at hlt
    | coe m =>
      have : m < 2 := by exact_mod_cast hlt
      interval_cases m <;> simp
  rcases h01 with h0 | h1
  · have hxg : x = genericPoint X :=
      (Specializes.antisymm (Order.coheight_eq_zero.mp h0 (genericPoint_specializes x))
        (genericPoint_specializes x)).eq
    subst hxg
    apply hIne
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine top_unique fun y _ => ?_
    have := closure_minimal (Set.singleton_subset_iff.mpr hx) I.support.isClosed
    rw [(genericPoint_spec X).def] at this
    exact this (Set.mem_univ y)
  · let Γ : PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne x h1
    have hΓ : Γ.genericPoint = x := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1
    refine genericPoint_notMem_support hD hA ht hbig hI Γ ?_
    rw [hΓ]
    exact hx

end MMP.Mori.RDivisor
