module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_formal_grading_tail`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_formal_grading_tail` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_formal_grading_tail

universe u

open CategoryTheory AlgebraicGeometry




lemma exists_finite_set_mem_pow {Q A : Type*} [AddCommMonoid Q] [AddMonoid.FG Q]
    [CommSemiring A] (I : Ideal A) (χ : Q → A) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hI : ∀ q, q ≠ 0 → χ q ∈ I) (N : ℕ) :
    ∃ S : Set Q, S.Finite ∧ ∀ q, q ∉ S → χ q ∈ I ^ N := by
  obtain ⟨s, hs⟩ := (inferInstance : AddMonoid.FG Q).out
  have key : ∀ q : Q, q = 0 ∨ ∃ g ∈ s, g ≠ 0 ∧ ∃ q', q = g + q' := by
    intro q
    have hq : q ∈ AddSubsemigroup.closure (s : Set Q) := by rw [hs]; trivial
    induction hq using AddSubsemigroup.closure_induction with
    | mem x hx =>
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h, 0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with rfl | ⟨g, hg, hg0, q', rfl⟩
      · simpa using hy
      · exact Or.inr ⟨g, hg, hg0, q' + y, by rw [add_assoc]⟩
  induction N with
  | zero => exact ⟨∅, Set.finite_empty, fun q _ => by simp⟩
  | succ N ih =>
    obtain ⟨S, hS, h⟩ := ih
    refine ⟨insert 0 (Set.image2 (· + ·) (s : Set Q) S), ?_, ?_⟩
    · exact (Set.Finite.image2 _ s.finite_toSet hS).insert 0
    · intro q hq
      rw [Set.mem_insert_iff, not_or] at hq
      rcases key q with h0 | ⟨g, hg, hg0, q', rfl⟩
      · exact absurd h0 hq.1
      · have : q' ∉ S := fun hq' => hq.2 ⟨g, hg, q', hq', rfl⟩
        rw [hadd, pow_succ']
        exact Ideal.mul_mem_mul (hI g hg0) (h q' this)

end Helpers_lem_tzn1_or_formal_grading_tail
