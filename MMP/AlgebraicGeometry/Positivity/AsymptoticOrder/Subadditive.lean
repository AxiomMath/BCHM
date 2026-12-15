module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystem
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear

/-!
# Subadditivity of the asymptotic order

Let `X` be a normal variety, `E` a divisor over `X` (`Mori.DivisorOver`), that is, a prime divisor
`E ⊆ Y` on a normal variety `Y` with a birational morphism `f : Y ⟶ X`, and `D₁, D₂` `ℝ`-Cartier
`ℝ`-divisors on `X`. For an `ℝ`-divisor `D` on `X`, let `|D|_ℚ`
(`Mori.RDivisor.rationalLinearSystem`) be the set of effective `ℝ`-divisors `ℚ`-linearly equivalent
to `D`, `ord_E` (`Mori.DivisorOver.ord`) the order along `E`, and
`o_E(D) = inf {ord_E(D') | D' ∈ |D|_ℚ}` (`Mori.DivisorOver.asymptoticOrder`) the asymptotic order
of `D` along `E`. The asymptotic order is subadditive: `o_E(D₁ + D₂) ≤ o_E(D₁) + o_E(D₂)` in
`[0, +∞]`. For `D₁' ∈ |D₁|_ℚ` and `D₂' ∈ |D₂|_ℚ`, the divisor `D₁' + D₂'` lies in `|D₁ + D₂|_ℚ` and
`ord_E(D₁' + D₂') = ord_E(D₁') + ord_E(D₂')`.

## Main results

* `Mori.DivisorOver.asymptoticOrder_add_le`: `o_E(D₁ + D₂) ≤ o_E(D₁) + o_E(D₂)`.

## Implementation notes

Nakayama [Nakayama2004] proves `o_E(D₁ + D₂) ≤ o_E(D₁) + o_E(D₂)` on a smooth projective complex
variety, where every divisor is Cartier. In `Mori.DivisorOver.asymptoticOrder_add_le`, `X` is a
locally Noetherian, quasi-compact, normal scheme over a field and `D₁, D₂` are assumed `ℝ`-Cartier
(`Flips.IsCartierCombination`). The `ℝ`-Cartier hypothesis makes `ord_E` additive on
`|D₁|_ℚ + |D₂|_ℚ`, since a divisor `ℚ`-linearly equivalent to an `ℝ`-Cartier divisor is again
`ℝ`-Cartier. The `ℝ`-Cartier hypothesis cannot be dropped: an `ℝ`-divisor that is not `ℝ`-Cartier
has no pull-back along `f`, and `Mori.DivisorOver.ord` assigns it the value `0`, so for `D₁` not
`ℝ`-Cartier and `D₂ = C - D₁` with `C` Cartier, `o_E(D₁) + o_E(D₂)` can vanish while `o_E(C) > 0`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem cc_add {D E : RDivisor X} (hD : MMP.Flips.IsCartierCombination D)
    (hE : MMP.Flips.IsCartierCombination E) : MMP.Flips.IsCartierCombination (D + E) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hE
  refine ⟨m + m', Fin.append r r', Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => (Fin.append L L' j).IsCartier)
      (fun i => ?_) (fun i => ?_) j
    · simpa using hL i
    · simpa using hL' i
  · simp [Fin.sum_univ_add]

private theorem cc_smul {D : RDivisor X} (hD : MMP.Flips.IsCartierCombination D)
    (c : ℝ) : MMP.Flips.IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  exact ⟨m, c • r, L, hL, by simp [Finset.smul_sum, smul_smul]⟩

private theorem cc_zero : MMP.Flips.IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩

private theorem cc_principal (φ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsCartierCombination (Divisor.toRDivisor (principalDivisor φ)) :=
  ⟨1, ![1], ![principalDivisor φ], fun j => by
        fin_cases j; exact Divisor.isCartier_principalDivisor φ, by simp; rfl⟩

private theorem cc_of_qLinearlyEquivalent {D D' : RDivisor X}
    (hD : MMP.Flips.IsCartierCombination D) (h : D'.QLinearlyEquivalent D) :
    MMP.Flips.IsCartierCombination D' := by
  obtain ⟨n, q, φ, h⟩ := h
  have : D' = D + ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) := by
    rw [← h]; abel
  rw [this]
  refine cc_add hD ?_
  refine Finset.sum_induction _ MMP.Flips.IsCartierCombination
    (fun a b => cc_add) cc_zero ?_
  intro i _
  exact cc_smul (cc_principal _) _

/-- **Subadditivity of the asymptotic order.** For a divisor `E` over a normal scheme `X` and
`ℝ`-Cartier divisors `D₁, D₂` on `X`, the asymptotic order `o_E = E.asymptoticOrder` satisfies
`o_E(D₁ + D₂) ≤ o_E(D₁) + o_E(D₂)` in `[0, +∞]`. -/
@[mmp "lem_nak_order_subadditive"]
public theorem asymptoticOrder_add_le (E : DivisorOver k sX) {D₁ D₂ : RDivisor X}
    (hD₁ : MMP.Flips.IsCartierCombination D₁) (hD₂ : MMP.Flips.IsCartierCombination D₂) :
    E.asymptoticOrder (D₁ + D₂) ≤ E.asymptoticOrder D₁ + E.asymptoticOrder D₂ := by
  unfold DivisorOver.asymptoticOrder
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun D₂' h₂ => le_iInf₂ fun D₁' h₁ => ?_
  have hc₁ := cc_of_qLinearlyEquivalent hD₁ h₁.2
  have hc₂ := cc_of_qLinearlyEquivalent hD₂ h₂.2
  have hmem : D₁' + D₂' ∈ (D₁ + D₂).rationalLinearSystem := by
    refine ⟨add_nonneg h₁.1 h₂.1, ?_⟩
    obtain ⟨n, q, φ, h⟩ := h₁.2
    obtain ⟨n', q', φ', h'⟩ := h₂.2
    refine ⟨n + n', Fin.append q q', Fin.append φ φ', ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← h, ← h']; abel
  refine (iInf₂_le (D₁' + D₂') hmem).trans ?_
  have := DivisorOver.ord_smul_add_smul E hc₁ hc₂ 1 1
  simp only [one_smul, one_mul] at this
  rw [this]
  exact ENNReal.ofReal_add_le

end MMP.Mori.DivisorOver
