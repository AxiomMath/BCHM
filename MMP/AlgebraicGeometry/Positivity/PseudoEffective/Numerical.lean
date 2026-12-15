module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigNumerical

/-!
# Pseudo-effectivity is a numerical property

Let `X` be a smooth projective variety over `ℂ` and `D, D'` two `ℝ`-divisors on `X` with `D`
pseudo-effective and `D'` numerically equivalent to `D`. Then `D'` is pseudo-effective.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.of_isWeilNumericallyEquivalentOver`: an `ℝ`-divisor
  numerically equivalent to a pseudo-effective `ℝ`-divisor is pseudo-effective.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism
`sX : X ⟶ Spec ℂ`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. Pseudo-effectivity
is `Mori.RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`, so
projectivity of `X` is not a separate hypothesis. Numerical equivalence of `D'` and `D` is
`Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along `sX`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from smoothness and are assumed
because `Mori.RDivisor.IsPseudoEffectiveOver` and `Flips.IsWeilNumericallyEquivalentOver` are
stated under them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Pseudo-effectivity is a numerical property.** Let `X` be a smooth projective variety over
`ℂ` with structure morphism `sX`, `D` a pseudo-effective `ℝ`-divisor on `X` and `D'` an
`ℝ`-divisor numerically equivalent to `D`. Then `D'` is pseudo-effective. -/
@[mmp "lem_nak_pseff_numerical"]
public theorem IsPseudoEffectiveOver.of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D D' : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    D'.IsPseudoEffectiveOver sX := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  refine IsBigOver.of_isWeilNumericallyEquivalentOver (D := D + ε • A) (hD.2 A hA ε hε) ?_
  unfold Flips.IsWeilNumericallyEquivalentOver at h ⊢
  rwa [add_sub_add_right_eq_sub]

end MMP.Mori.RDivisor
