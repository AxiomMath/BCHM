module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Numerical
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderNumerical

/-!
# Numerical invariance of Nakayama's negative part `N_σ`

Let `X` be a smooth projective variety over `ℂ` and `D, D'` two `ℝ`-divisors on `X` with `D' ≡ D`.
If `N = N_σ(D)` is Nakayama's negative part of `D`, then `N = N_σ(D')`. Indeed, `N_σ(D)` is the
`ℝ`-divisor whose coefficient along each prime divisor `Γ` of `X` is the numerical order `σ_Γ(D)`,
and is defined when `D` is pseudo-effective. Pseudo-effectivity of `D` passes to `D'`, and
`σ_Γ(D') = σ_Γ(D)` for every `Γ`.

## Main results

* `Mori.RDivisor.IsSigmaNegativePart.of_isWeilNumericallyEquivalentOver`: numerically equivalent
  `ℝ`-divisors have the same negative part.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances `IsLocallyNoetherian X`,
`CompactSpace X` and `IsNormal X` follow from smoothness and are assumed because
`Mori.RDivisor.IsSigmaNegativePart` is stated under them. The condition `N = N_σ(D)` is
`Mori.RDivisor.IsSigmaNegativePart`, which contains the pseudo-effectivity of `D` and hence the
projectivity of `X`. Numerical equivalence `D' ≡ D` is `Flips.IsWeilNumericallyEquivalentOver` over
`Spec ℂ` along `sX`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **The negative part is a numerical invariant.** Let `X` be a smooth projective variety over `ℂ`
with structure morphism `sX`, and `D, D'` two numerically equivalent `ℝ`-divisors on `X`. If
`N = N_σ(D)`, then `N = N_σ(D')`. -/
@[mmp "lem_nak_n_sigma_numerical"]
public theorem IsSigmaNegativePart.of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D D' N : RDivisor X} (hN : D.IsSigmaNegativePart sX N)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    D'.IsSigmaNegativePart sX N := by
  refine ⟨hN.1.of_isWeilNumericallyEquivalentOver h, hN.2, fun Γ => ?_⟩
  rw [hN.3 Γ]
  exact (DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver _ hN.1 h).symm

end MMP.Mori.RDivisor
