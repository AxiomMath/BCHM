module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_derivative_ideal_generators_algebra`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_derivative_ideal_generators_algebra` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_derivative_ideal_generators_algebra


def genSet {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) (k : ℕ) : Set A :=
  {s | ∃ l' : List (Derivation R A A), l'.length ≤ k ∧ (∀ e ∈ l', e ∈ E) ∧
        ∃ g ∈ G, l'.foldr (fun e x ↦ e x) g = s}

lemma genSet_mono {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) {k m : ℕ} (hkm : k ≤ m) :
    Ideal.span (genSet E G k) ≤ Ideal.span (genSet E G m) := by
  apply Ideal.span_mono
  rintro s ⟨l', h1, h2, g, hg⟩
  exact ⟨l', h1.trans hkm, h2, g, hg⟩

lemma apply_mem_genSet {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) (k : ℕ) :
    ∀ δ ∈ Submodule.span A E, ∀ x ∈ Ideal.span (genSet E G k),
      δ x ∈ Ideal.span (genSet E G (k + 1)) := by
  intro δ hδ
  induction hδ using Submodule.span_induction with
  | mem e he =>
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨l', h1, h2, g, hg, rfl⟩ := hs
      apply Ideal.subset_span
      refine ⟨e :: l', by simpa using h1, ?_, g, hg, rfl⟩
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | h
      · exact he
      · exact h2 e' h
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a y hy hy' =>
      have : e (a • y) = a • e y + y • e a := Derivation.leibniz e a y
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ hy') ?_
      exact Ideal.mul_mem_right _ _ (genSet_mono E G (Nat.le_succ k) hy)
  | zero => intro x _; simp
  | add D1 D2 _ _ h1 h2 =>
    intro x hx
    rw [Derivation.add_apply]; exact add_mem (h1 x hx) (h2 x hx)
  | smul c D _ hD =>
    intro x hx
    rw [Derivation.smul_apply]; exact Ideal.mul_mem_left _ _ (hD x hx)

end Helpers_lem_tzn1_derivative_ideal_generators_algebra
