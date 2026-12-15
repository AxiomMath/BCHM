module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSub
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubPseudoEffective
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Removing part of the negative part of Nakayama's σ-decomposition

Let `X` be a smooth projective variety over `ℂ`, `D` an `ℝ`-divisor on `X` with negative part
`N = N_σ(D)`, and `F` an `ℝ`-divisor with `0 ≤ F ≤ N`. Then `D - F` is pseudo-effective and
`N - F = N_σ(D - F)`: for every prime divisor `Γ`,
`σ_Γ(D - F) = σ_Γ(D) - coeff_Γ(F) = coeff_Γ(N) - coeff_Γ(F)`.

## Main results

* `RDivisor.IsSigmaNegativePart.sub`: if `N = N_σ(D)` and `0 ≤ F ≤ N`, then `N - F = N_σ(D - F)`.

## Implementation notes

`N = N_σ(D)` is the predicate `RDivisor.IsSigmaNegativePart`, which includes the pseudo-effectivity
of `D` along the structure morphism `sX : X ⟶ Spec ℂ`, and with it the projectivity of `X`.
Smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`, which provides the variety structure the
predicate needs.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (D : RDivisor X) : MMP.Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- **Removing part of the negative part.** Let `X` be a smooth projective variety over `ℂ`,
`D` an `ℝ`-divisor on `X` with negative part `N = N_σ(D)`, and `F` an `ℝ`-divisor with
`0 ≤ F ≤ N`. Then `N - F = N_σ(D - F)`. -/
@[mmp "lem_nak_n_sigma_subtract"]
public theorem IsSigmaNegativePart.sub {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {D N F : RDivisor X} (h : D.IsSigmaNegativePart sX N) (hF₀ : 0 ≤ F) (hFN : F ≤ N) :
    (D - F).IsSigmaNegativePart sX (N - F) := by
  have hle : ∀ Γ : PrimeDivisor X, ENNReal.ofReal (F.coeff Γ) ≤
      (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX)
        Γ).sigma D := fun Γ =>
    (ENNReal.ofReal_le_ofReal (hFN Γ)).trans (h.ofReal_coeff Γ).le
  refine ⟨h.isPseudoEffectiveOver.sub_of_coeff_le_sigma hF₀ hle, sub_nonneg.2 hFN, fun Γ => ?_⟩
  have h1 := DivisorOver.sigma_sub_add_ord (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX)
    (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) Γ)
    h.isPseudoEffectiveOver hF₀ hle
  have h3 := DivisorOver.ord_ofPrimeDivisor (k := ℂ) (sX := sX)
    (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) Γ
    (isCartierCombination_of_isSmoothVariety' (sX := sX) F)
  rw [h3] at h1
  have h2 : ENNReal.ofReal ((N - F).coeff Γ) + ENNReal.ofReal (F.coeff Γ) =
      ENNReal.ofReal (N.coeff Γ) := by
    have hF0 : 0 ≤ F.coeff Γ := hF₀ Γ
    rw [← ENNReal.ofReal_add _ hF0]
    · congr 1
      show (N Γ - F Γ) + F Γ = N Γ
      ring
    · have := hFN Γ
      show 0 ≤ N Γ - F Γ
      linarith
  rw [h.ofReal_coeff Γ] at h2
  rw [← h1] at h2
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h2

end MMP.Mori.RDivisor

end
