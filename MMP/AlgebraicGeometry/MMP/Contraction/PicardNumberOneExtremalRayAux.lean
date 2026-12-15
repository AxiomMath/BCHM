module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeRayAbsolute
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.SupportingDivisorStein
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula

/-!
Degrees of pull-backs from the relative to the absolute setting, used to show that a contraction of
relative Picard number one contracts an extremal ray.
-/

@[expose] public section

namespace MMP.PicardNumberOneRayContraction

open CategoryTheory AlgebraicGeometry
open MMP.Mori




/-- The pull-back of an invertible sheaf from the base has degree zero on the image in `N₁(X)` of
every class of `N₁(X/U)`. -/
theorem degree_pullback_relativeToAbsolute_eq_zero_aux {k : Type} [Field k]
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

end MMP.PicardNumberOneRayContraction
