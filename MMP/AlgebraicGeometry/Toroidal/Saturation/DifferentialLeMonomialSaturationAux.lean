module

public import Mathlib
public import MMP.Attr

/-!
Presheaf derivations kill restricted sections, used to show that the differential saturation lies in
the monomial saturation (`DifferentialLeMonomialSaturation.lean`).
-/

@[expose] public section

namespace MMP.DifferentialMonomialSaturation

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



end MMP.DifferentialMonomialSaturation
