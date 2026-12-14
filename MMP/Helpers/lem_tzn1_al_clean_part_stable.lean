module

public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

/-!
# Flat pullback of effective Cartier divisors (deprecated module)

The inverse image of an effective Cartier divisor under a flat morphism is an effective Cartier
divisor. This is `Stacks.Divisors.isPullbackDefined_of_flat`, in the module this one re-exports;
the lemma `isEffectiveCartierDivisor_comap_of_flat'` formerly here duplicated it, and its
ring-theoretic step `isRegular_algebraMap_of_flat'` is `IsSMulRegular.of_flat`.
-/

deprecated_module "Use `Stacks.Divisors.isPullbackDefined_of_flat` from \
  `StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic`."
  (since := "2026-11-28")
