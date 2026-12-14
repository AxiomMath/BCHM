module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_normalization_components`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_normalization_components` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_normalization_components

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits




/-- A point specializing to a generic point of an irreducible component is that point. -/
theorem eq_of_specializes_of_mem_genericPoints {α : Type*} [TopologicalSpace α]
    [T0Space α] {x y : α} (hy : y ∈ genericPoints α) (h : x ⤳ y) : x = y := by
  have h1 : closure {y} ⊆ closure {x} :=
    closure_minimal (by simpa using specializes_iff_mem_closure.1 h) isClosed_closure
  have h2 : closure {x} ⊆ closure {y} := hy.2 isIrreducible_singleton.closure h1
  exact (h.antisymm (specializes_iff_mem_closure.2 (by simpa using h2 (subset_closure rfl)))).eq


end Helpers_lem_tzn1_qt_normalization_components
