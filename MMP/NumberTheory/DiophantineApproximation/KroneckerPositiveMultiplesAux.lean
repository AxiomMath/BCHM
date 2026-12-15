module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bcv_conv_positive_multiples`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_conv_positive_multiples` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_conv_positive_multiples


lemma exists_pos_forall_int_le_abs_add {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℤ, δ ≤ |x + c| := by
  have h0 : 0 < Int.fract x := by
    rcases (Int.fract_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx ⌊x⌋
      have := Int.self_sub_floor x
      linarith
  have h1 := Int.fract_lt_one x
  refine ⟨min (Int.fract x) (1 - Int.fract x), lt_min h0 (by linarith), fun c => ?_⟩
  have hf : x = Int.fract x + ⌊x⌋ := by
    have := Int.self_sub_floor x
    linarith
  rcases le_or_gt 0 (⌊x⌋ + c) with hj | hj
  · have : (0 : ℝ) ≤ ((⌊x⌋ + c : ℤ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : ((⌊x⌋ + c : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊x⌋ + c ≤ -1)
    push_cast at this
    rw [abs_of_neg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

end Helpers_lem_bcv_conv_positive_multiples
