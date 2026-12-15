module
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import MMP.Attr

/-!
# Pushouts of commutative monoids

Let `a : R →+ P` and `c : R →+ Q` be homomorphisms of additive monoids, with `P` and `Q`
commutative. The pushout of `a` and `c` is the quotient of `P × Q` by the smallest additive
congruence containing all pairs `((a r + p, q), (p, c r + q))` for `r ∈ R`, `p ∈ P`, `q ∈ Q`. It is
again a commutative monoid.

## Main definitions

* `AddCommMonoid.Pushout a c`: the pushout of `a : R →+ P` and `c : R →+ Q`.

## Implementation notes

* The pushout is the quotient `AddCon.Quotient` of `P × Q` by the congruence `addConGen` of the
  generating relation, and is an `abbrev`, so that it inherits the `AddCommMonoid` structure of
  `AddCon.Quotient`. The class of `(p, q)` is the coercion of `((p, q) : P × Q)` into the
  quotient.
* `R` is only assumed to be an additive monoid, not necessarily commutative.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

namespace MMP

/-- The **pushout** of homomorphisms of commutative monoids `a : R →+ P` and `c : R →+ Q`: the
quotient of `P × Q` by the smallest additive congruence identifying `(a r + p, q)` with
`(p, c r + q)` for all `r`, `p`, `q`. -/
@[mmp "def_tzn1_qt_pushout_monoid"]
public abbrev AddCommMonoid.Pushout {R P Q : Type*} [AddMonoid R] [AddCommMonoid P]
    [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q) : Type _ :=
  (addConGen fun x y : P × Q => ∃ r p q, x = (a r + p, q) ∧ y = (p, c r + q)).Quotient

end MMP
