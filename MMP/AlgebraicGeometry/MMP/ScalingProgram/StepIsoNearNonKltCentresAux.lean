module

public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Divisors of the function field along a birational map (deprecated module)

The lemmas formerly here hold for any field `k` and any universe, and are in
`MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport`, which this module
re-exports: the `k`-linearity of the map `θ : k(Y) → k(X)` induced by a rational map over `k` is
`MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq`, and the transport of the valuation of a
divisor `E` over `Y` along a `k`-linear isomorphism `k(Y) ≅ k(X)` is
`E.isDivisorOfFunctionField.comap_ringEquiv e he`, from
`MMP.Flips.ProperDivisorOver.isDivisorOfFunctionField` and
`MMP.Flips.IsDivisorOfFunctionField.comap_ringEquiv`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport`."
  (since := "2026-11-28")
