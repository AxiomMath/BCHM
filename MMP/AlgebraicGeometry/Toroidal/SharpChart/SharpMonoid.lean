module
public import MMP.Attr
public import MMP.Formalized.def_tzn1_toric_monoid

/-!
# Sharp monoids

An additive monoid `Q` is *sharp* if `0` is the only additive unit of `Q`: for all `a b : Q`,
`a + b = 0` implies `a = 0`. A toric monoid `Q` (`IsToricAddMonoid`) embeds in the group
`Algebra.GrothendieckAddGroup Q`, and `Q` is sharp exactly when `0` is the only element `g` of
`Algebra.GrothendieckAddGroup Q` such that both `g` and `-g` come from elements of `Q`.

## Main definitions

* `IsSharpAddMonoid`: an additive monoid `Q` is sharp, i.e. `AddUnits Q` is trivial.

## Implementation notes

`IsSharpAddMonoid Q` is Mathlib's `Subsingleton (AddUnits Q)`, the standard way Mathlib records
that a monoid has no nontrivial units; it is an `abbrev`, so Mathlib lemmas stated under
`[Subsingleton (AddUnits Q)]`, such as `IsAddUnit.eq_zero` and `isAddUnit_iff_eq_zero`, apply to a
sharp monoid directly. `IsSharpAddMonoid` is defined for an arbitrary additive monoid rather than
for toric monoids only. For a cancellative commutative monoid `Q`, an element `q` of `Q` whose
negative in `Algebra.GrothendieckAddGroup Q` lies in the image of `Q` is exactly an additive unit
of `Q`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

namespace MMP

/-- An additive monoid `Q` is *sharp* if the only additive unit of `Q` is `0`, i.e. the group of
units `AddUnits Q` is trivial. -/
@[mmp "def_tzn1_or_sharp_monoid"]
public abbrev IsSharpAddMonoid (Q : Type*) [AddMonoid Q] : Prop := Subsingleton (AddUnits Q)

end MMP
