module

public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset
public import Mathlib.Tactic.Linter.DeprecatedModule
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Separatedness, canonical divisors on open subsets and snc sub-divisors (deprecated module)

The lemmas formerly here are the cases over `ℂ` and in `Scheme.{0}` of library results that hold
over any field and in any universe, in the modules this one re-exports:

* a normal variety `X` is separated, `MMP.Mori.IsNormalVariety.isSeparated`, so that
  `hX.isSeparated.1 : IsSeparated (X ↘ ⊤_ Scheme)`;
* the restriction of a canonical divisor to a nonempty open subscheme is canonical,
  `MMP.Mori.Divisor.IsCanonicalDivisor.restrictOpen`;
* a reduced divisor whose components are among those of an snc divisor is snc,
  `MMP.Flips.IsSNCDivisor.of_support_subset`.

A real `0 < δ < 1` below finitely many positive reals `f a`, `a ∈ s`, is Mathlib's
`Finset.exists_between'` applied to `{0}` and `insert 1 (s.image f)`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp`, \
  `MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal` or \
  `MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset` instead."
  (since := "2026-11-28")
