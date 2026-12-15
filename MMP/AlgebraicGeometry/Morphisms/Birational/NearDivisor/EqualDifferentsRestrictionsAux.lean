module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
The zero pluricanonical form, used to show that equal differents give equal restrictions.
Used in `MMP/AlgebraicGeometry/Morphisms/Birational/NearDivisor/EqualDifferentsRestrictions.lean`.
-/

@[expose] public section

namespace MMP.EqualDifferentsRestrictions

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


end MMP.EqualDifferentsRestrictions
