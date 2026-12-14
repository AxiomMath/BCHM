module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_toric_valuations`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_toric_valuations` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_toric_valuations

universe u

open AlgebraicGeometry TopologicalSpace




lemma of'_add {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

lemma of'_ne_zero {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero




end Helpers_lem_tzn1_qt_toric_valuations
