module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution

/-!
Helpers of card `lem_bnv_semiample_effective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_semiample_effective` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_semiample_effective

universe u

open CategoryTheory AlgebraicGeometry





/-- The target of a dominant morphism from an irreducible space is irreducible. -/
theorem irreducibleSpace_of_isDominant' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have hd : DenseRange f := IsDominant.denseRange (f := f)
  have hX : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have h1 : IsIrreducible (f '' Set.univ) := hX.image _ f.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, hd.closure_eq] at h2
  exact (irreducibleSpace_def Y).2 h2


end Helpers_lem_bnv_semiample_effective
