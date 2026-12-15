module

public import Mathlib
public import MMP.Attr

/-!
The vector span of an affine image of a range, used to put bounded sets of a rational affine
subspace in a rational simplex.
-/

@[expose] public section

namespace MMP.BoundedInRationalSimplex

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




end MMP.BoundedInRationalSimplex
