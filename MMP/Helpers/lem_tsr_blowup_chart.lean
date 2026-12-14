module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tsr_blowup_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_blowup_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_blowup_chart

universe u v w

open CategoryTheory AlgebraicGeometry




set_option maxHeartbeats 1600000 in

/-- The product of the characters `χ^x` and `χ^y` is `χ^{x + y}`. -/
theorem of'_mul_of' {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] (x y : M) :
    AddMonoidAlgebra.of' k M x * AddMonoidAlgebra.of' k M y =
      AddMonoidAlgebra.of' k M (x + y) := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

end Helpers_lem_tsr_blowup_chart
