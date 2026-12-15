module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Subadditivity of the numerical order

Let `X` be a smooth variety over `ℂ`, `E` a divisor over `X` and `D₁, D₂` `ℝ`-divisors on `X`.
Nakayama's numerical order `σ_E` (`DivisorOver.sigma`) is subadditive:
`σ_E(D₁ + D₂) ≤ σ_E(D₁) + σ_E(D₂)` in `[0, +∞]`.

For an ample `ℝ`-divisor `A`, the divisor `A / 2` is ample, and
`DivisorOver.asymptoticOrder_add_le` gives
`o_E(D₁ + D₂ + A) ≤ o_E(D₁ + A / 2) + o_E(D₂ + A / 2) ≤ σ_E(D₁) + σ_E(D₂)`, where `o_E` is the
asymptotic order `DivisorOver.asymptoticOrder`; taking the supremum over `A` gives
`σ_E(D₁ + D₂) ≤ σ_E(D₁) + σ_E(D₂)`.

## Main results

* `DivisorOver.sigma_add_le`: `σ_E(D₁ + D₂) ≤ σ_E(D₁) + σ_E(D₂)`.

## Implementation notes

Nakayama [Nakayama2004, III.1] states subadditivity of `σ_E` for pseudo-effective `D₁, D₂` on a
smooth projective variety. The proof of `DivisorOver.sigma_add_le` uses neither pseudo-effectivity
nor projectivity: smoothness makes every `ℝ`-divisor `ℝ`-Cartier, which is what
`DivisorOver.asymptoticOrder_add_le` needs. Both hypotheses are therefore omitted, and
`DivisorOver.sigma_add_le` holds for all `ℝ`-divisors `D₁, D₂` on a smooth complex variety.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

namespace MMP.Mori.DivisorOver

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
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

/-- A positive multiple of an ample `ℝ`-divisor is ample. -/
private theorem isRelativelyAmple_smul' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {A : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) {c : ℝ} (hc : 0 < c) :
    Flips.IsRelativelyAmple sX (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    simp [Finset.smul_sum, smul_smul]⟩

/-- **Subadditivity of the numerical order.** For a divisor `E` over a smooth complex variety `X`
and `ℝ`-divisors `D₁, D₂` on `X`, `σ_E(D₁ + D₂) ≤ σ_E(D₁) + σ_E(D₂)` in `[0, +∞]`. -/
@[mmp "lem_nak_sigma_subadditive"]
public theorem sigma_add_le {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (E : DivisorOver ℂ sX)
    (D₁ D₂ : RDivisor X) :
    E.sigma (D₁ + D₂) ≤ E.sigma D₁ + E.sigma D₂ := by
  unfold sigma
  refine iSup₂_le fun A hA => ?_
  have hA2 : Flips.IsRelativelyAmple sX ((1 / 2 : ℝ) • A) :=
    isRelativelyAmple_smul' hA (by norm_num)
  have heq : D₁ + D₂ + A = (D₁ + (1 / 2 : ℝ) • A) + (D₂ + (1 / 2 : ℝ) • A) := by
    ext Γ
    simp
    ring
  rw [heq]
  refine (asymptoticOrder_add_le E (isCartierCombination_of_isSmoothVariety' (sX := sX) _)
    (isCartierCombination_of_isSmoothVariety' (sX := sX) _)).trans ?_
  exact add_le_add (le_iSup₂_of_le ((1 / 2 : ℝ) • A) hA2 le_rfl)
    (le_iSup₂_of_le ((1 / 2 : ℝ) • A) hA2 le_rfl)

end MMP.Mori.DivisorOver
