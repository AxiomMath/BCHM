module
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import MMP.Attr

/-!
# Toric monoids

A *toric monoid* is a commutative monoid `Q`, written additively, which is finitely generated,
cancellative (so that `Q` embeds in its group completion `Qᵍᵖ`), whose group completion `Qᵍᵖ` is
torsion free, and which is saturated in `Qᵍᵖ`: if `x ∈ Qᵍᵖ` and `n • x ∈ Q` for some integer
`n ≥ 1`, then `x ∈ Q`. Equivalently, a toric monoid is a saturated (normal) affine monoid.

## Main definitions

* `IsToricAddMonoid`: the predicate that an additive commutative monoid is a toric monoid.

## Implementation notes

The group completion `Qᵍᵖ` is Mathlib's `Algebra.GrothendieckAddGroup Q`, with the map
`Q → Qᵍᵖ` given by `Algebra.GrothendieckAddGroup.of`; saturation is stated for elements of
`Qᵍᵖ` and membership in the range of this map.

The class extends Mathlib's `IsAffineAddMonoid` (finitely generated, cancellative and with unique
division `n • a = n • b → a = b` for `n ≠ 0`). For a cancellative monoid, unique division in `Q` is
equivalent to torsion-freeness of `Qᵍᵖ`: an element `a - b` of `Qᵍᵖ` with `n • (a - b) = 0`
gives `n • a = n • b` in `Q` by cancellation. So the torsion-freeness of `Qᵍᵖ` is recorded in this
intrinsic form.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

namespace MMP

/-- A *toric monoid* is an affine additive monoid (finitely generated, cancellative and
torsion free) which is saturated in its group completion: an element `x` of the Grothendieck
group with `n • x` in (the image of) `Q` for some `n ≠ 0` already lies in `Q`. -/
@[mmp "def_tzn1_toric_monoid"]
public class IsToricAddMonoid (Q : Type*) [AddCommMonoid Q] : Prop extends IsAffineAddMonoid Q where
  /-- `Q` is saturated in its group completion `Qᵍᵖ`. -/
  mem_range_of_nsmul_mem_range : ∀ {n : ℕ} (x : Algebra.GrothendieckAddGroup Q), n ≠ 0 →
    n • x ∈ Set.range (Algebra.GrothendieckAddGroup.of (M := Q)) →
      x ∈ Set.range (Algebra.GrothendieckAddGroup.of (M := Q))

end MMP
