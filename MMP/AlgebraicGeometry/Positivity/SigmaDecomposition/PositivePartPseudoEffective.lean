module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.PositivePart
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartNonneg

/-!
# The positive part `P_σ(D)` is pseudo-effective

Let `X` be a smooth projective variety over `ℂ` and `D` a pseudo-effective `ℝ`-divisor on `X`
with negative part `N = N_σ(D)`. The positive part `P_σ(D) = D - N_σ(D)` is pseudo-effective:
the coefficient of `N` along every prime divisor `Γ` is the numerical order `σ_Γ(D)`, and
removing from `D` an effective divisor whose coefficients are bounded by the numerical orders of
`D` keeps it pseudo-effective.

## Main results

* `Mori.RDivisor.IsSigmaPositivePart.isPseudoEffectiveOver`: if `P = P_σ(D)` then `P` is
  pseudo-effective.

## Implementation notes

`P = P_σ(D)` is the predicate `Mori.RDivisor.IsSigmaPositivePart`, which asks for an `ℝ`-divisor
`N` with `N = N_σ(D)` and `P = D - N`. Pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver`
along the structure morphism `sX : X ⟶ Spec ℂ`; smoothness is
`AlgebraicGeometry.IsSmoothVariety ℂ sX`, which provides the variety structure the predicates
need.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **The positive part is pseudo-effective.** Let `X` be a smooth projective variety over `ℂ`
with structure morphism `sX`, and `D`, `P` `ℝ`-divisors on `X` with `P = P_σ(D)`. Then `P` is
pseudo-effective. -/
@[mmp "lem_nak_p_sigma_pseff"]
public theorem IsSigmaPositivePart.isPseudoEffectiveOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D P : RDivisor X} (h : D.IsSigmaPositivePart sX P) :
    P.IsPseudoEffectiveOver sX := by
  obtain ⟨N, hN, rfl⟩ := h
  exact hN.isPseudoEffectiveOver.sub_of_coeff_le_sigma hN.nonneg
    (fun Γ => (hN.ofReal_coeff Γ).le)

end MMP.Mori.RDivisor

end
