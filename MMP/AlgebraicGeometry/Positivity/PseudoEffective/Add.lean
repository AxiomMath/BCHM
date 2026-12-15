module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigPseudoEffective

/-!
# The sum of pseudo-effective divisors is pseudo-effective

On a normal projective variety over a field, the sum of two pseudo-effective `ℝ`-divisors is
pseudo-effective: for pseudo-effective `D₁`, `D₂`, an ample `A` and `ε > 0`, the divisor
`D₁ + (ε/2) A` is big, so `D₁ + D₂ + ε A = (D₁ + (ε/2) A) + (D₂ + (ε/2) A)` is a big divisor plus
a pseudo-effective one, hence big.

## Main results

* `RDivisor.IsPseudoEffectiveOver.add`: the sum of two pseudo-effective `ℝ`-divisors is
  pseudo-effective.

## Implementation notes

[BCHM] works on a smooth projective variety over `ℂ`; the argument only uses that `X` is a normal
projective variety, and works over an arbitrary field `k`, so the statement is made in that
generality (a smooth variety is normal). The variety `X` is an integral, locally Noetherian,
quasi-compact normal scheme with structure morphism `sX : X ⟶ Spec k`. Pseudo-effectivity is
`RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`, so
projectivity of `X` is not a separate hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **The sum of pseudo-effective divisors is pseudo-effective.** Let `X` be a normal projective
variety over a field `k` with structure morphism `sX`, and `D₁`, `D₂` pseudo-effective
`ℝ`-divisors on `X`. Then `D₁ + D₂` is pseudo-effective. -/
@[mmp "lem_nak_pseff_add"]
public theorem IsPseudoEffectiveOver.add {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D₁ D₂ : RDivisor X} (hD₁ : D₁.IsPseudoEffectiveOver sX)
    (hD₂ : D₂.IsPseudoEffectiveOver sX) :
    (D₁ + D₂).IsPseudoEffectiveOver sX := by
  refine ⟨hD₁.1, fun A hA ε hε => ?_⟩
  have hA' : MMP.Flips.IsRelativelyAmple sX ((ε / 2) • A) := by
    obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
    refine ⟨m, fun j => ε / 2 * r j, L, hm, fun j => by have := hr j; positivity, hL, ?_⟩
    rw [hAeq, Finset.smul_sum]
    simp [mul_smul]
  have h1 := hD₁.2 A hA (ε / 2) (by positivity)
  have h2 := (hD₂.2 A hA (ε / 2) (by positivity)).isPseudoEffectiveOver
  have h3 := IsBigOver.add_of_isPseudoEffectiveOver h1 h2
  have : D₁ + (ε / 2) • A + (D₂ + (ε / 2) • A) = D₁ + D₂ + ε • A := by
    module
  rwa [this] at h3

end MMP.Mori.RDivisor
