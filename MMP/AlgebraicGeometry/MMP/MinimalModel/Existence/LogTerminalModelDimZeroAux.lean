module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bmn_c_zero`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bmn_c_zero` is a card.
-/

@[expose] public section

namespace Helpers_lem_bmn_c_zero

open CategoryTheory AlgebraicGeometry




/-- The identity partial isomorphism defines the identity rational map. -/
theorem toRationalMap_refl (X : Scheme.{0}) :
    (Scheme.PartialIso.refl X).toRationalMap = Scheme.RationalMap.id X := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  exact ⟨⊤, dense_univ, le_rfl, le_rfl, by
    simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id]
    rfl⟩

end Helpers_lem_bmn_c_zero
