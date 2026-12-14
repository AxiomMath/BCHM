module

public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Injectivity of `Div(X) → Div(X)_ℝ` and uniqueness of `K_X` (deprecated module)

The lemmas formerly here are special cases of library results, in the modules this one
re-exports:

* the map from divisors to `ℝ`-divisors is injective, `MMP.Mori.Divisor.toRDivisor_injective`;
* two canonical divisors of a normal variety over a perfect field are linearly equivalent,
  `MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor`, which holds in any universe and
  for canonical divisors of any two (necessarily equal) dimensions.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Divisor.Basic` or \
  `MMP.AlgebraicGeometry.MMP.Threefold.Canonical` instead."
  (since := "2026-11-28")
