module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigSmul

/-!
# Positive multiples of pseudo-effective divisors

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`t > 0` a real number. Then `t D` is pseudo-effective: for an ample `ℝ`-divisor `A` and `ε > 0`,
the divisor `D + (ε / t) A` is big, hence so is `t D + ε A = t (D + (ε / t) A)`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.smul`: a positive real multiple of a pseudo-effective
  `ℝ`-divisor is pseudo-effective.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, and smoothness of `X` is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec ℂ`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from it; they are assumed
because the divisor predicates are stated under them. Pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a
pseudo-effective `ℝ`-divisor on `X` and `t > 0`. Then `t • D` is pseudo-effective. -/
@[mmp "lem_nak_pseff_scale"]
public theorem IsPseudoEffectiveOver.smul {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) {t : ℝ} (ht : 0 < t) :
    (t • D).IsPseudoEffectiveOver sX := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  have h := (hD.2 A hA (ε / t) (div_pos hε ht)).smul ht
  have e : t • (D + (ε / t) • A) = t • D + ε • A := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht.ne']
  rwa [e] at h

end MMP.Mori.RDivisor
