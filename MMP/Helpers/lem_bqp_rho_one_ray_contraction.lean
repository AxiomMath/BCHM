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
Helpers of card `lem_bqp_rho_one_ray_contraction`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_rho_one_ray_contraction` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_rho_one_ray_contraction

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

end Helpers_lem_bqp_rho_one_ray_contraction
