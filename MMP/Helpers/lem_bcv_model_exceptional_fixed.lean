module

public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# Pull-backs of `ℝ`-Cartier divisors (deprecated module)

The lemmas formerly here are library results:

* `MMP.Flips.IsRCartierPullback.isRCartier` (in
  `MMP.AlgebraicGeometry.Singularities.ExceptionalPullback`, which this module re-exports): a
  divisor with an `ℝ`-Cartier pull-back is `ℝ`-Cartier;
* `MMP.Mori.RationalMap.transformDivisor_nonneg`: the birational transform of an effective
  divisor is effective, for any rational map.

Only a deprecated alias of the first remains.
-/

public section

@[deprecated (since := "2026-11-28")]
alias Helpers_lem_bcv_model_exceptional_fixed.isRCartier_of_isRCartierPullback' :=
  MMP.Flips.IsRCartierPullback.isRCartier
