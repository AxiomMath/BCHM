module

public import Mathlib
public import MMP.Attr

/-!
Transport of morphisms to an étale base change, used to show that étale base change preserves
`𝒟`-saturation (`MMP/AlgebraicGeometry/Toroidal/EtaleBaseChange/DSaturated.lean`).
-/

@[expose] public section

namespace MMP.EtaleBaseChangeSaturation

universe u

open CategoryTheory AlgebraicGeometry Opposite








/-- A derivation of `𝒪_X` relative to `a` is a derivation relative to `c = a ≫ π`. -/
noncomputable def ofBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B)
    {c : X ⟶ B} (hc : a ≫ π = c)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation a.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation c.c where
  d := δ.d
  d_mul := δ.d_mul
  d_map := δ.d_map
  d_app := fun {Y} s => by
    subst hc
    exact δ.d_app (X := op (π ⁻¹ᵁ Y.unop)) (π.app Y.unop s)


theorem foldr_map_ofBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B)
    {c : X ⟶ B} (hc : a ≫ π = c)
    (l : List ((PresheafOfModulesOfCommRing.unit X.presheaf).Derivation a.c))
    (V : X.Opens) (g : Γ(X, V)) :
    List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g (l.map (ofBase a π hc)) =
      List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g l := by
  induction l with
  | nil => rfl
  | cons δ l ih => exact congrArg (fun x => δ.d (X := op V) x) ih


end MMP.EtaleBaseChangeSaturation
