module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_saturation_inclusion`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_saturation_inclusion` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_saturation_inclusion

universe u

open CategoryTheory AlgebraicGeometry Opposite




theorem presheafDerivation_kills_appLE {X T : Scheme.{u}} (g : X ⟶ T)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (V : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ ⊤) (s : Γ(T, ⊤)) :
    δ.d (X := op V) (g.appLE ⊤ V hV s) = 0 := by
  have h1 : g.appLE ⊤ V hV s = X.presheaf.map (homOfLE hV).op (g.app ⊤ s) := rfl
  rw [h1]
  have := δ.d_map (homOfLE hV).op (g.app ⊤ s)
  refine this.trans ?_
  have h3 : δ.d (g.app ⊤ s) = 0 := δ.d_app (X := op ⊤) s
  rw [h3]
  exact map_zero _



end Helpers_lem_tzn1_or_saturation_inclusion
