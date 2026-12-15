module

public import Mathlib
public import MMP.Attr

/-!
Products of monomials in a monoid algebra, used for the charts of the blow-up of a monomial ideal
(`MMP/AlgebraicGeometry/Toric/NormalizedBlowup/BlowupCharts.lean`).
-/

@[expose] public section

namespace MMP.MonomialBlowupCharts

universe u v w

open CategoryTheory AlgebraicGeometry




set_option maxHeartbeats 1600000 in

/-- The product of the characters `χ^x` and `χ^y` is `χ^{x + y}`. -/
theorem of'_mul_of' {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] (x y : M) :
    AddMonoidAlgebra.of' k M x * AddMonoidAlgebra.of' k M y =
      AddMonoidAlgebra.of' k M (x + y) := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

end MMP.MonomialBlowupCharts
