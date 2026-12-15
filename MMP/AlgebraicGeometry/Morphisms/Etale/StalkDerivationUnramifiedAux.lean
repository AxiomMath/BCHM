module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_centred_chart_residue_derivation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_residue_derivation` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_residue_derivation

universe u

open AlgebraicGeometry




theorem derivation_eq_zero_of_formallyUnramified
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (D : Derivation A B N) : D = 0 := by
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D D b]
  simp [Subsingleton.elim (KaehlerDifferential.D A B b) 0]

end Helpers_lem_tzn1_centred_chart_residue_derivation
