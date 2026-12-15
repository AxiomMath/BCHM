module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystem
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor

/-!
# The asymptotic order along a prime divisor is bounded by every representative

Let `X` be a normal variety, `D` an `ℝ`-divisor on `X` and `Γ` a prime divisor of `X`. For every
`D' ∈ |D|_ℚ` the coefficient of `Γ` in `D'` bounds the asymptotic order from above:
`o_Γ(D) ≤ coeff_Γ(D')`.

## Main results

* `Mori.DivisorOver.asymptoticOrder_ofPrimeDivisor_le_coeff`: `o_Γ(D) ≤ coeff_Γ(D')` for
  `D' ∈ |D|_ℚ`.

## Implementation notes

The asymptotic order `Mori.DivisorOver.asymptoticOrder` takes values in `ℝ≥0∞`, so the
coefficient enters through `ENNReal.ofReal`; it is nonnegative because `D'` is effective.

Nakayama [Nakayama2004] works on a smooth projective complex variety, where every divisor is
`ℝ`-Cartier. No such hypothesis is needed here: if `D'` is `ℝ`-Cartier then
`ord_Γ(D') = coeff_Γ(D')` (`Mori.DivisorOver.ord_ofPrimeDivisor`), and otherwise `D'` has no
pull-back along `𝟙_X`, so `ord_Γ(D') = 0 ≤ coeff_Γ(D')` by effectivity.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- **A representative dominates the asymptotic order.** For a prime divisor `Γ` of a normal
variety `X`, an `ℝ`-divisor `D` on `X` and `D' ∈ |D|_ℚ`, `o_Γ(D) ≤ coeff_Γ(D')`. -/
@[mmp "lem_nak_order_representative_dominates"]
public theorem asymptoticOrder_ofPrimeDivisor_le_coeff (hX : IsNormalVariety k sX)
    (Γ : PrimeDivisor X) {D D' : RDivisor X} (hD' : D' ∈ D.rationalLinearSystem) :
    (ofPrimeDivisor k hX Γ).asymptoticOrder D ≤ ENNReal.ofReal (D'.coeff Γ) := by
  refine iInf₂_le D' hD' |>.trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hc : MMP.Flips.IsCartierCombination D'
  · exact (ord_ofPrimeDivisor hX Γ hc).le
  · haveI := (ofPrimeDivisor k hX Γ).isLocallyNoetherian
    haveI := (ofPrimeDivisor k hX Γ).isNormal
    have hn : ¬ ∃ G : RDivisor (ofPrimeDivisor k hX Γ).Y,
        MMP.Flips.IsRCartierPullback (ofPrimeDivisor k hX Γ).f D' G := by
      rintro ⟨G, m, r, L, L', hL, hDe, -, -⟩
      exact hc ⟨m, r, L, hL, by rw [hDe]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
    unfold ord
    rw [dif_neg hn]
    exact hD'.1 Γ

end MMP.Mori.DivisorOver
