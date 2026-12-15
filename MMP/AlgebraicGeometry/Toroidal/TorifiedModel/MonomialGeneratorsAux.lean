module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_model_torific_finite_generators`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_finite_generators` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_finite_generators

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry






/-- In a noetherian ring, an ideal spanned by a set is spanned by a finite subset of it. -/
theorem exists_finset_span_eq_aux {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, (T : Set R) ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) := by
  classical
  obtain ⟨T0, hT0⟩ := Ideal.fg_of_isNoetherianRing (Ideal.span S)
  have hmem : ∀ t : T0, ∃ T : Finset R, (T : Set R) ⊆ S ∧ (t : R) ∈ Ideal.span (T : Set R) :=
    fun t => Submodule.mem_span_finite_of_mem_span
      (show (t : R) ∈ Ideal.span S by rw [← hT0]; exact Ideal.subset_span t.2)
  choose f hf1 hf2 using hmem
  refine ⟨T0.attach.biUnion f, ?_, le_antisymm ?_ (Ideal.span_mono ?_)⟩
  · intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion] at hx
    obtain ⟨t, -, hx⟩ := hx
    exact hf1 t hx
  · rw [← hT0, Ideal.span_le]
    intro t ht
    refine Ideal.span_mono ?_ (hf2 ⟨t, ht⟩)
    intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨⟨t, ht⟩, Finset.mem_attach _ _, hx⟩
  · intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion] at hx
    obtain ⟨t, -, hx⟩ := hx
    exact hf1 t hx

/-- The image of a nonempty set under a map into a noetherian ring generates the same ideal as the
image of finitely many, and at least one, of its points. -/
theorem exists_fin_span_range_aux {R P : Type*} [CommRing R] [IsNoetherianRing R]
    (f : P → R) (J : Set P) (hJ : J.Nonempty) :
    ∃ s, 1 ≤ s ∧ ∃ q : Fin s → P, (∀ i, q i ∈ J) ∧
      Ideal.span (f '' J) = Ideal.span (Set.range fun i ↦ f (q i)) := by
  classical
  obtain ⟨j0, hj0⟩ := hJ
  obtain ⟨T, hTS, hT⟩ := exists_finset_span_eq_aux (f '' J)
  obtain ⟨T', hT'J, hT'⟩ := Finset.subset_set_image_iff.1 hTS
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset P, Q = insert j0 T' := ⟨_, rfl⟩
  have hQJ : (Q : Set P) ⊆ J := by
    intro x hx
    rw [hQ] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hj0
    · exact hT'J hx
  have hT'Q : (T' : Set P) ⊆ Q := by
    intro x hx
    rw [hQ]
    exact Finset.mem_insert_of_mem hx
  have hIP : Ideal.span (f '' J) = Ideal.span (f '' (Q : Set P)) := by
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono hQJ))
    rw [hT, ← hT', Finset.coe_image]
    exact Ideal.span_mono (Set.image_mono hT'Q)
  have hr : Set.range (fun i : Fin Q.card ↦ f (Q.equivFin.symm i : P)) = f '' (Q : Set P) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (Q.equivFin.symm i).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Q.equivFin ⟨x, hx⟩, by simp⟩
  refine ⟨Q.card, Finset.card_pos.2 ⟨j0, by rw [hQ]; exact Finset.mem_insert_self _ _⟩,
    fun i => (Q.equivFin.symm i : P), fun i => hQJ (Q.equivFin.symm i).2, ?_⟩
  rw [hr]; exact hIP

end Helpers_lem_tzn1_qt_model_torific_finite_generators
