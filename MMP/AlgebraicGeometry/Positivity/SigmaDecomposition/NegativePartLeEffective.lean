module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderNumerical
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderEffectiveBound
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor

/-!
# Nakayama's negative part is bounded by numerically equivalent effective divisors

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X`,
`N = N_σ(D)` the negative part of Nakayama's σ-decomposition of `D`, and `D' ≥ 0` an `ℝ`-divisor
numerically equivalent to `D`. Then `N ≤ D'`.

For a prime divisor `Γ` of `X`, write `σ_Γ` for Nakayama's asymptotic order of vanishing along `Γ`,
`ord_Γ` for the order of vanishing along `Γ`, and `coeff_Γ` for the coefficient of `Γ` in an
`ℝ`-divisor. Then `coeff_Γ(N) = σ_Γ(D) = σ_Γ(D')`, as `σ_Γ` depends only on the numerical class of
a divisor, and `σ_Γ(D') ≤ ord_Γ(D') = coeff_Γ(D')`, as `D'` is effective.

## Main results

* `IsSigmaNegativePart.le_of_isWeilNumericallyEquivalentOver`: the negative part `N_σ(D)` of a
  pseudo-effective `ℝ`-divisor `D` is bounded above by every effective `ℝ`-divisor numerically
  equivalent to `D`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances `IsLocallyNoetherian X`,
`CompactSpace X` and `IsNormal X` follow from smoothness; they are assumed because
`RDivisor.IsSigmaNegativePart` and `Flips.IsWeilNumericallyEquivalentOver` are stated under them.
`N = N_σ(D)` is `RDivisor.IsSigmaNegativePart sX D N`, which contains the pseudo-effectivity of
`D` and hence the projectivity of `X`. Numerical equivalence `D' ≡ D` is
`Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D`, numerical equivalence over `Spec ℂ` along
`sX`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, and `D, D'`
numerically equivalent `ℝ`-divisors on `X` with `D'` effective. If `N = N_σ(D)` is the negative
part of Nakayama's σ-decomposition of `D`, then `N ≤ D'`. -/
@[mmp "lem_nak_n_sigma_below_effective"]
public theorem IsSigmaNegativePart.le_of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D D' N : RDivisor X} (hN : D.IsSigmaNegativePart sX N) (hD' : 0 ≤ D')
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    N ≤ D' := by
  intro Γ
  have hD'c : Flips.IsCartierCombination D' := by
    classical
    have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
    let e := D'.support.equivFin
    refine ⟨D'.support.card, fun j => D' (e.symm j),
      fun j => Finsupp.single (e.symm j : PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
    rw [Equiv.sum_comp e.symm (fun p : D'.support => D' p • DivisorWithCoeffs.mapCoeffs
      (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : PrimeDivisor X) (1 : ℤ))),
      Finset.sum_coe_sort D'.support (fun p => D' p • DivisorWithCoeffs.mapCoeffs
      (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
    conv_lhs => rw [← Finsupp.sum_single D']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]
  have hproj : IsGrothendieckProjective sX := hN.1.1
  have key : ENNReal.ofReal (N.coeff Γ) ≤ ENNReal.ofReal (D'.coeff Γ) := by
    rw [hN.3 Γ,
      ← DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver _ hN.1 h,
      ← DivisorOver.ord_ofPrimeDivisor (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX)
        Γ hD'c]
    exact DivisorOver.sigma_le_ofReal_ord hproj _ hD'
  exact (ENNReal.ofReal_le_ofReal_iff (hD' Γ)).1 key

end MMP.Mori.RDivisor
