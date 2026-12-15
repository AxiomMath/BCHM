module

public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Intersection numbers of `ℝ`-Cartier divisors with proper curves (deprecated module)

The results formerly here live, under library names and over any field and universe, in the
module this one re-exports:

* the intersection number `IntNum` is `MMP.Flips.HasIntersectionNumber`, with
  `MMP.Flips.HasIntersectionNumber.unique`, `.sub`, `.neg`, `MMP.Flips.hasIntersectionNumber_zero`,
  `MMP.Flips.IsCartierCombination.exists_hasIntersectionNumber` and
  `MMP.Flips.isRelativelyNef_iff_hasIntersectionNumber`;
* the projection formula is `MMP.Flips.IsRCartierPullback.hasIntersectionNumber` and
  `MMP.Flips.IsRCartierPullback.hasIntersectionNumber_zero`;
* a pull-back of an `ℝ`-Cartier divisor is `ℝ`-Cartier by
  `MMP.Flips.IsRCartierPullback.isCartierCombination_pullback`, and its argument by
  `MMP.Flips.IsRCartierPullback.isCartierCombination`;
* positivity on contracted curves is `MMP.Flips.IsRelativelyAmple.pos_of_hasIntersectionNumber`
  and `MMP.Flips.IsRelativelyAntiAmple.neg_of_hasIntersectionNumber`;
* the sign of `p^*D - q^*D_Y` is `MMP.Flips.IsRCartierPullback.hasIntersectionNumber_sub_nonpos`,
  and the vanishing on curves missing the support is
  `MMP.Flips.HasIntersectionNumber.eq_zero_of_disjoint`;
* `MMP.Mori.ProperCurve.exists_mem_closure_ne`, `MMP.Mori.ProperCurve.not_isContractedBy_of_isIso`,
  `MMP.Flips.IsCartierCombination.neg`, `MMP.Flips.IsCartierCombination.sub` and
  `AlgebraicGeometry.Scheme.RationalMap.exists_partialMap_of_isIso_morphismRestrict` replace the
  remaining lemmas.

Elsewhere in the library, the existence of pull-backs along dominant morphisms is
`MMP.Flips.existsUnique_isRCartierPullback`, and the separatedness of a variety is
`Stacks.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Intersection.RIntersectionNumber` instead."
  (since := "2026-11-28")
