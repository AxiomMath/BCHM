module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive

/-!
# The numerical order of an effective divisor is bounded by its order

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X` and `G` an effective
`ℝ`-divisor on `X`. Then Nakayama's numerical order `σ_E(G)` (`Mori.DivisorOver.sigma`) is at most
the order `ord_E(G)` (`Mori.DivisorOver.ord`).

## Main results

* `Mori.DivisorOver.sigma_le_ofReal_ord`: `σ_E(G) ≤ ord_E(G)` for an effective `ℝ`-divisor `G`.

## Implementation notes

The numerical order takes values in `ℝ≥0∞ = [0, +∞]`, and the real number `ord_E(G)` enters
through `ENNReal.ofReal`. As `G` is effective, `ord_E(G) ≥ 0`, so nothing is lost.

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX` and projectivity is
`IsGrothendieckProjective sX`. Effectivity of `G` is `0 ≤ G`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14, 2004, §III.1
-/

open CategoryTheory AlgebraicGeometry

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

/-- **The numerical order of an effective divisor is bounded by its order.** Let `X` be a
smooth projective variety over `ℂ` with structure morphism `sX`, `E` a divisor over `X` and `G`
an effective `ℝ`-divisor on `X`. Then `σ_E(G) ≤ ord_E(G)`. -/
@[mmp "lem_nak_sigma_effective_bound"]
public theorem sigma_le_ofReal_ord {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (hX : IsGrothendieckProjective sX)
    (E : DivisorOver ℂ sX) {G : RDivisor X} (hG : 0 ≤ G) :
    E.sigma G ≤ ENNReal.ofReal (E.ord G) := by
  have hle : E.asymptoticOrder G ≤ ENNReal.ofReal (E.ord G) :=
    iInf₂_le (f := fun D' (_ : D' ∈ G.rationalLinearSystem) => ENNReal.ofReal (E.ord D')) G
      ⟨hG, 0, Fin.elim0, Fin.elim0, by simp⟩
  refine iSup₂_le fun A hA => ?_
  calc E.asymptoticOrder (G + A)
      ≤ E.asymptoticOrder G + E.asymptoticOrder A :=
        asymptoticOrder_add_le E (isCartierCombination_of_isSmoothVariety' (sX := sX) G)
          (isCartierCombination_of_isSmoothVariety' (sX := sX) A)
    _ = E.asymptoticOrder G := by
        rw [asymptoticOrder_eq_zero_of_isRelativelyAmple hX E hA, add_zero]
    _ ≤ _ := hle

end MMP.Mori.DivisorOver
