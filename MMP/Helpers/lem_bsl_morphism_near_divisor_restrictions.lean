module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
Helpers of card `lem_bsl_morphism_near_divisor_restrictions`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_morphism_near_divisor_restrictions` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_morphism_near_divisor_restrictions

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori






/-- The `1`-canonical form of the zero top form is zero. -/
theorem toPluriForms_zero' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} : (0 : RationalTopForms sX n).toPluriForms sX = 0 := by
  letI := functionFieldAlgebra sX
  exact (PiTensorProduct.tprod X.functionField
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])).map_coord_zero
      (0 : Fin 1) rfl


end Helpers_lem_bsl_morphism_near_divisor_restrictions
