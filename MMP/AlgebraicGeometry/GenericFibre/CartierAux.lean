module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
Irreducibility of the source of a dominant morphism, used to restrict Cartier divisors to the
generic fibre (`MMP/AlgebraicGeometry/GenericFibre/Cartier.lean`).
-/

@[expose] public section

namespace MMP.GenericFibreCartierRestriction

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


end MMP.GenericFibreCartierRestriction
