module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus

/-!
Helpers of card `lem_cbf_vertical_minimum_zero`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_cbf_vertical_minimum_zero` is a card.
-/

@[expose] public section

namespace Helpers_lem_cbf_vertical_minimum_zero

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





open scoped Classical in

open scoped Classical in



theorem isUnit_of_ord_eq_zero {R : Type*} [CommRing R] {x : R} (hx : Ring.ord R x = 0) :
    IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff] at hx
  have : Ideal.span {x} = ⊤ := by
    rw [← Ideal.Quotient.subsingleton_iff]
    exact hx
  rwa [Ideal.span_singleton_eq_top] at this



end Helpers_lem_cbf_vertical_minimum_zero
