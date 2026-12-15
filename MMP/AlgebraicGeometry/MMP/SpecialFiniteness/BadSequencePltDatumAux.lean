module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.RelativelyAmpleSmul

/-!
Helpers of card `lem_bsl_bad_plt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_bad_plt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_bad_plt

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux






/-- The coefficientwise bookkeeping of the last step: the coefficients `x` of `Θ¹_i`, `a` of `A^♭`,
`t` of `Θ_i`, `y` of `Θ_∞` and `c` of `Δ⁺` at one prime divisor of `Σ`. -/
theorem coeff_bookkeeping_aux {β₀ δ x a t y c : ℝ} (hβ₀ : 0 < β₀) (hδ : 0 < δ)
    (hx : β₀ ≤ x) (hxa : a ≤ x) (ha0 : 0 ≤ a) (haβ : 0 < a → β₀ ≤ a)
    (ht : |t - x| < min (β₀ / 4) (δ / 4)) (hxy : |x - y| < δ / 4) (hy0 : 0 ≤ y)
    (hc1 : y + δ / 2 < c) (hc2 : c < y + δ) :
    β₀ / 4 ≤ t - a / 2 ∧ a / 2 ≤ t ∧ 0 < t ∧ t ≤ c ∧ |t - y| < δ ∧ 0 ≤ c ∧ |c - y| < δ := by
  have h1 := lt_of_lt_of_le ht (min_le_left _ _)
  have h2 := lt_of_lt_of_le ht (min_le_right _ _)
  rw [abs_lt] at h1 h2 hxy
  have hat : β₀ / 4 ≤ t - a / 2 := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := haβ h; linarith
  refine ⟨hat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · rw [abs_lt]; constructor <;> linarith


end Aux

end Helpers_lem_bsl_bad_plt
