module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents

/-!
Helpers of card `lem_tzn1_model_normal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_model_normal` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_model_normal

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Relative affine space over a normal scheme is normal, since it is smooth over it. -/
lemma isNormal_affineSpace_of_isNormal (n : Type u) [Finite n] (Y : Scheme.{u})
    [IsNormal Y] : IsNormal 𝔸(n; Y) :=
  isNormal_of_smooth (𝔸(n; Y) ↘ Y)

end Helpers_lem_tzn1_model_normal
