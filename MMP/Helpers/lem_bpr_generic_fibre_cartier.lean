module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
Helpers of card `lem_bpr_generic_fibre_cartier`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bpr_generic_fibre_cartier` is a card.
-/

@[expose] public section

namespace Helpers_lem_bpr_generic_fibre_cartier

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace




/-- The image of an irreducible space under a dominant morphism is irreducible. -/
theorem irreducibleSpace_of_isDominant {A B : Scheme.{u}} (f : A ⟶ B) [IsDominant f]
    [IrreducibleSpace A] : IrreducibleSpace B := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ A).image _ f.continuous.continuousOn
  have := h.closure
  rwa [f.denseRange.closure_range] at this


end Helpers_lem_bpr_generic_fibre_cartier
