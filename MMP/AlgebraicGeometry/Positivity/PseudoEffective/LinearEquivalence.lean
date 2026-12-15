module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigLinearEquivalence

/-!
# Pseudo-effectivity is invariant under `ℝ`-linear equivalence

Pseudo-effectivity of `ℝ`-divisors on a normal projective variety `X` over `ℂ` is preserved by
`ℝ`-linear equivalence: if `D` is a pseudo-effective `ℝ`-divisor on `X` and `D'` is an
`ℝ`-divisor on `X` that is `ℝ`-linearly equivalent to `D`, then `D'` is pseudo-effective.

## Main results

* `RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent`: an `ℝ`-divisor `ℝ`-linearly
  equivalent to a pseudo-effective `ℝ`-divisor is pseudo-effective.

## Implementation notes

Pseudo-effectivity of an `ℝ`-divisor on a scheme `X` is expressed by
`RDivisor.IsPseudoEffectiveOver` along a structure morphism `X ⟶ Spec ℂ`. Since
`RDivisor.IsPseudoEffectiveOver` includes projectivity of this morphism, projectivity of `X` is not
a separate hypothesis. Projectivity of the structure morphism, together with normality,
irreducibility, local noetherianity and compactness of `X`, makes `X` a normal projective variety
over `ℂ`: an irreducible normal scheme is integral, and a projective morphism is separated and of
finite type. Since the base field is `ℂ`, the scheme `X` lives in `Scheme.{0}`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468, arXiv:math/0610203, §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Pseudo-effectivity is invariant under `ℝ`-linear equivalence.** Let `X` be a normal
projective variety over `ℂ` with structure morphism `sX`, and `D, D'` `ℝ`-divisors on `X` with `D`
pseudo-effective and `D'` `ℝ`-linearly equivalent to `D`. Then `D'` is pseudo-effective. -/
@[mmp "lem_bnv_pseff_linear_equivalence"]
public theorem IsPseudoEffectiveOver.of_rLinearlyEquivalent {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IrreducibleSpace X] {D D' : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (hD' : D'.RLinearlyEquivalent D) : D'.IsPseudoEffectiveOver sX := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  refine IsBigOver.of_rLinearlyEquivalent (hD.2 A hA ε hε) ?_
  obtain ⟨k, r, φ, h⟩ := hD'
  exact ⟨k, r, φ, by rw [← h]; abel⟩

end MMP.Mori.RDivisor
