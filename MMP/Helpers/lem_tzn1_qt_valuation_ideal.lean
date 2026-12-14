module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_valuation_ideal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_valuation_ideal` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_valuation_ideal

universe u

open AlgebraicGeometry TopologicalSpace




theorem one_le_ord_iff {R : Type*} [CommRing R] (x : R) :
    1 ≤ Ring.ord R x ↔ ¬ IsUnit x := by
  unfold Ring.ord
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, Ne, Module.length_eq_zero_iff,
    not_subsingleton_iff_nontrivial, Ideal.Quotient.nontrivial_iff, Ne,
    Ideal.span_singleton_eq_top]

end Helpers_lem_tzn1_qt_valuation_ideal
