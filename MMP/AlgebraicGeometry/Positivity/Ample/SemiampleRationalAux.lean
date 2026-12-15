module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleEmbedding
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Abundance.ComplementedNefThreefold
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces

/-!
Irreducibility of the source of a dominant morphism, used to show that semiample `ℚ`-divisors are
`ℚ`-semiample (`SemiampleRational.lean`).
-/

@[expose] public section

namespace MMP.SemiampleRationalDivisor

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


end MMP.SemiampleRationalDivisor
