module

public import Mathlib
public import MMP.Attr

/-!
Order of vanishing along a boundary component, used to describe its ideal by monomials
(`MMP/AlgebraicGeometry/Toric/BoundaryComponentIdealMonomials.lean`).
-/

@[expose] public section

namespace MMP.BoundaryComponentIdealMonomials

universe u

open AlgebraicGeometry TopologicalSpace




theorem one_le_ord_iff {R : Type*} [CommRing R] (x : R) :
    1 ≤ Ring.ord R x ↔ ¬ IsUnit x := by
  unfold Ring.ord
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, Ne, Module.length_eq_zero_iff,
    not_subsingleton_iff_nontrivial, Ideal.Quotient.nontrivial_iff, Ne,
    Ideal.span_singleton_eq_top]

end MMP.BoundaryComponentIdealMonomials
