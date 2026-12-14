module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleEmbedding
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Abundance.ComplementedNefThreefold
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces

/-!
Helpers of card `lem_voc_semiample_rational`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_voc_semiample_rational` is a card.
-/

@[expose] public section

namespace Helpers_lem_voc_semiample_rational

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Fourfold

section Helpers

theorem irreducibleSpace_of_isDominant' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have hd : DenseRange f := IsDominant.denseRange (f := f)
  have hX : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have h1 : IsIrreducible (f '' Set.univ) := hX.image _ f.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, hd.closure_eq] at h2
  exact (irreducibleSpace_def Y).2 h2

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]





end Helpers


end Helpers_lem_voc_semiample_rational
