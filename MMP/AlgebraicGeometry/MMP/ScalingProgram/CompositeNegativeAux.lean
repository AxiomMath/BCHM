module

public import MMP.AlgebraicGeometry.Singularities.FunctionFieldIdentification
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Identifications of function fields along rational maps (deprecated module)

The lemmas formerly here are the cases over `ℂ` and in `Scheme.{0}` of library results that hold
over any field and in any universe, in the modules this one re-exports:

* a ring isomorphism `k(Y) ≅ k(X)` inducing a point `Spec k(X) ⟶ Y` read off a pair of
  birational dominant morphisms, `AlgebraicGeometry.exists_bijective_ringHom_of_specMap_eq`;
* a ring map out of a stalk is determined by the point it induces,
  `AlgebraicGeometry.Scheme.specMap_comp_fromSpecStalk_inj`;
* the point `Spec k(X) ⟶ X` of the identity rational map is the generic point,
  `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_id`;
* the point `Spec k(X) ⟶ Z` of a composite `g ∘ f`, `f` dominant, is
  `Spec k(X) ⟶ Spec k(Y) ⟶ Z`, `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_comp`;
* a normal variety is separated, `MMP.Mori.IsNormalVariety.isSeparated`;
* divisors of the function field transport along an isomorphism of function fields over `k`,
  `MMP.Flips.IsDivisorOfFunctionField.comap_of_bijective`;
* `f(η_E)` is the generic point of the centre of a divisor `(Y, f, E)` over `X` with `f` proper,
  `MMP.Flips.ProperDivisorOver.isGenericPoint_center`;
* the log discrepancy does not depend on the canonical divisor it is computed with,
  `MMP.Flips.IsLogDiscrepancy.eq`, and one computed with some canonical divisor is one computed
  with any canonical divisor `K` with `K + D` `ℝ`-Cartier,
  `MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor` in
  `MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Singularities.FunctionFieldIdentification` or \
  `MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp` instead."
  (since := "2026-11-28")
