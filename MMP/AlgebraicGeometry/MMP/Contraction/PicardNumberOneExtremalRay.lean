module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.PicardNumberOneRay
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierRelativelyAmple
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeRayAbsolute
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.SupportingDivisorStein
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula

/-!
# A contraction of relative Picard number one contracts an extremal ray

Let `f : X ⟶ Z` be a projective contraction of normal projective varieties with
`ρ(X/Z) = 1`. Then there is an extremal ray `R` of the closed cone of curves `NE̅(X)` such that
an irreducible curve `C ⊆ X` is mapped to a point by `f` if and only if its numerical class
`[C] ∈ N₁(X)` lies in `R`.

Since `ρ(X/Z) = 1`, some curve `C₀` is contracted by `f` and `N₁(X/Z) = ℝ [C₀]`. An `f`-ample
Cartier divisor is positive on every contracted curve, so `NE̅(X/Z) = ℝ_{≥0} [C₀]`, an extremal
ray of itself, whose image `R` in `N₁(X)` is an extremal ray of `NE̅(X)`. A contracted curve has
class in `R`; conversely, for an ample divisor `A` on `Z`, `f^* A` vanishes on `R`, so a curve
`C` with class in `R` has `(A · f_* C) = 0`, and `f(C)` is a point.

## Main results

* `Flips.IsContraction.exists_isExtremalRay_of_relativePicardNumber_eq_one`: a projective
  contraction `f` with `ρ(X/Z) = 1` contracts exactly the curves whose class lies in an extremal
  ray of `NE̅(X)`.

## Implementation notes

The base field is algebraically closed of characteristic zero and the schemes live in
`Scheme.{0}`, whereas [BCHM] works over `ℂ`. Normal projective varieties are schemes with
`[IsNormal X]` and `[AlgebraicGeometry.IsProjectiveVariety k sX]`. A projective contraction is
`Flips.IsContraction` together with `IsGrothendieckProjective f`. Irreducible curves are
`Mori.ProperCurve`, `f(C)` being a point is `Mori.ProperCurve.IsContractedBy`, and the numerical
class of `C` is `Mori.OneCycle.numericalClass` of its cycle.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- The pull-back of an invertible sheaf from the base has degree zero on the image in `N₁(X)` of
every class of `N₁(X/U)`. -/
private theorem degree_pullback_relativeToAbsolute_eq_zero_aux {k : Type} [Field k]
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsSeparated sU] [LocallyOfFiniteType sU] (π : X ⟶ U) (hπ : π ≫ sU = sX) (L : U.Modules)
    [SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.2 L]
    (z : RelativeNumericalCurveClasses sX π) :
    NumericalCurveClasses.degree sX ((Scheme.Modules.pullback π).obj L)
      (relativeToAbsolute sX π z) = 0 := by
  obtain ⟨Z, rfl⟩ := relativeNumericalClass_surjective sX π z
  show OneCycle.degree ℝ sX _ (Z : OneCycle ℝ sX) = 0
  rw [OneCycle.degree_apply]
  refine Finset.sum_eq_zero fun C hC => ?_
  beta_reduce
  rw [ProperCurve.degree_pullback_eq_zero_of_isContractedBy π hπ C (Z.2 hC) L]
  simp

/-- **A contraction of relative Picard number one contracts an extremal ray.** Let
`f : X ⟶ Z` be a projective contraction of normal projective varieties over an algebraically
closed field of characteristic zero with `ρ(X/Z) = 1`. Then there is an extremal ray `R` of
`NE̅(X)` such that a curve `C ⊆ X` is mapped to a point by `f` if and only if `[C] ∈ R`. -/
@[mmp "lem_bqp_rho_one_ray_contraction"]
public theorem IsContraction.exists_isExtremalRay_of_relativePicardNumber_eq_one
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} [IsNormal X] [IsNormal Z]
    [AlgebraicGeometry.IsProjectiveVariety k sX] [AlgebraicGeometry.IsProjectiveVariety k sZ]
    {f : X ⟶ Z}
    (hf : IsContraction k sZ sX f) (hfp : IsGrothendieckProjective f)
    (hρ : relativePicardNumber sX f = 1) :
    ∃ R : Set (NumericalCurveClasses sX),
      IsExtremalRay ℝ (closedConeOfCurves sX : Set (NumericalCurveClasses sX)) R ∧
        ∀ C : ProperCurve sX, C.IsContractedBy f ↔ OneCycle.numericalClass sX (C.cycle ℝ) ∈ R := by
  classical
  have hcomp : f ≫ sZ = sX := hf.comp_eq
  haveI hXv : AlgebraicGeometry.IsVariety k sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : QuasiCompact sX := inferInstance
  haveI : LocallyOfFiniteType sX := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  obtain ⟨H, hH, -⟩ := MMP.Mori.IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp
    (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sX) (genericPoint X)
  have hHf : IsRelativelyAmpleCartier f H := IsRelativelyAmpleCartier.of_spec hH f
  have hanti : IsRelativelyAntiAmple f (-Divisor.toRDivisor H) := by
    refine ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hHf, ?_⟩
    simp
  obtain ⟨hext, -⟩ := IsRelativelyAntiAmple.isExtremalRay_relativeClosedConeOfCurves
    (inferInstance : AlgebraicGeometry.IsProjectiveVariety k sX)
    (inferInstance : AlgebraicGeometry.IsProjectiveVariety k sZ) hcomp hρ hanti
  have hray := isExtremalRay_image_relativeToAbsolute sX sZ f hcomp hext
  refine ⟨_, hray, fun C => ⟨fun hC => ?_, fun hC => ?_⟩⟩
  · refine ⟨C.relativeClass f hC, ?_, ?_⟩
    · exact subset_closure (relativeClass_mem_relativeConeOfCurves hC)
    · exact isNaturalRelativeMap_relativeToAbsolute sX f
        ⟨C.cycle ℝ, C.cycle_mem_relativeOneCycles hC⟩
  · obtain ⟨w₀, -, hw₀⟩ := hC
    obtain ⟨AU, hAU⟩ := MMP.Mori.IsProjectiveVariety.exists_isAmple_cartierDivisorSheaf
      (sX := sZ)
    refine MMP.ProgramBaseChange.isContractedBy_of_degree_pullback_eq_zero f hcomp
      (MMP.CartierDivisor.sheaf AU)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Z _).mpr hAU) C ?_
    have h0 := degree_pullback_relativeToAbsolute_eq_zero_aux f hcomp
      (MMP.CartierDivisor.sheaf AU) w₀
    rw [hw₀, NumericalCurveClasses.degree_numericalClass, OneCycle.degree_cycle] at h0
    exact_mod_cast h0

end MMP.Flips
