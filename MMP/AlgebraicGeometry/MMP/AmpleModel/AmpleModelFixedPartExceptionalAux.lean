module

public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Operations on relatively ample divisors

This module re-exports `MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations`, which proves
that the relatively ample `ℝ`-divisors over a morphism `f` form a convex cone containing the
`f`-ample Cartier divisors, and that `H + n f^*L` is ample over a composite `f ≫ g` for all large
`n` when `H` is `f`-ample and `L` is `g`-ample.

## Main results

* `MMP.Flips.IsRelativelyAmple.add`, `MMP.Flips.IsRelativelyAmple.smul`,
  `MMP.Flips.IsRelativelyAmple.sum`: the `f`-ample `ℝ`-divisors form a convex cone.
* `MMP.Flips.IsRelativelyAmpleCartier.isRelativelyAmple_toRDivisor`: an `f`-ample Cartier
  divisor is `f`-ample as an `ℝ`-divisor.
* `MMP.Flips.IsRelativelyAmpleCartier.eventually_add_nsmul_of_iso_pullback`: `H + n f^*L` is
  `(f ≫ g)`-ample for all large `n`.
-/
