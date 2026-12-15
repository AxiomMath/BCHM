module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bcv_bounded_in_rational_simplex`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_bounded_in_rational_simplex` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_bounded_in_rational_simplex

universe u

open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{u}}






lemma vectorSpan_range_affine {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v0 : V) (e : Fin n → V) :
    vectorSpan ℝ (Set.range fun s : Fin n → ℝ => v0 + ∑ j, s j • e j) =
      Submodule.span ℝ (Set.range e) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨s, rfl⟩, y, ⟨t, rfl⟩, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun j => s j - t j, ?_⟩
    simp [sub_smul, Finset.sum_sub_distrib]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h := vsub_mem_vectorSpan ℝ (s := Set.range fun s : Fin n → ℝ => v0 + ∑ j, s j • e j)
      ⟨Pi.single j 1, rfl⟩ ⟨0, rfl⟩
    convert h using 1
    simp [Pi.single_apply]




end Helpers_lem_bcv_bounded_in_rational_simplex
