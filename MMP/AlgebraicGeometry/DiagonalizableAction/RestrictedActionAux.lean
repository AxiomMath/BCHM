module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.IsoOffCentreAux

/-!
Helpers of card `lem_tzn1_qt_slice_torified_toroidal_restricted_action`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_torified_toroidal_restricted_action` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_torified_toroidal_restricted_action

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




theorem appLE_id_apply' {X : Scheme.{u}} (U : X.Opens) (h : U ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U)
    (s : Γ(X, U)) : Scheme.Hom.appLE (𝟙 X) U U h s = s := by
  have : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id (Opposite.op U)
  show (Scheme.Hom.app (𝟙 X) U ≫ X.presheaf.map (homOfLE h).op) s = s
  rw [this]
  rfl

/-- Homogeneity of a section for an action is transported along a morphism of acting groups
`ρ`, the degree `c` becoming `ρ^* c`. -/
theorem appLE_homogeneous_restrict {A₁ A₂ X B B₁ : Scheme.{u}} (a₁ pr₁ : A₁ ⟶ X)
    (a₂ pr₂ : A₂ ⟶ X) (fs₁ : A₁ ⟶ B₁) (fs₂ : A₂ ⟶ B) (ρ : B₁ ⟶ B)
    (g : A₁ ⟶ A₂) (e1 : a₁ = g ≫ a₂) (e2 : pr₁ = g ≫ pr₂) (e3 : g ≫ fs₂ = fs₁ ≫ ρ)
    (c : Γ(B, ⊤)) (c₁ : Γ(B₁, ⊤)) (hc : ρ.appTop c = c₁)
    (V : X.Opens) (s : Γ(X, V))
    (hs : a₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_left s =
      fs₂.appLE ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) le_top c *
        pr₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_right s) :
    a₁.appLE V (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) inf_le_left s =
      fs₁.appLE ⊤ (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) le_top c₁ *
        pr₁.appLE V (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) inf_le_right s := by
  have key := Helpers_lem_tzn1_qt_torific_quotient_iso.appLE_homogeneous_aux''
    a₁ pr₁ a₂ pr₂ (fs₁ ≫ ρ) fs₂ (𝟙 X) g
    (by rw [Category.comp_id]; exact e1) (by rw [Category.comp_id]; exact e2) e3 c V V le_rfl s hs
  have hcomp := Scheme.Hom.comp_appLE fs₁ ρ ⊤ (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) (le_top.trans (by simp))
  subst hc
  erw [hcomp] at key
  erw [appLE_id_apply'] at key
  exact key

/-- The morphism `Spec k[N'] ⟶ Spec k[N]` induced by `π` pulls the function `χ^λ` back to
`χ^{π λ}`. -/
theorem appTop_chr_mapDomain {k : Type u} [Field k] {N N' : Type u} [AddCommMonoid N]
    [AddCommMonoid N'] (π : N →+ N') (χ : N) :
    (((bialgSpec (.of k)).map
      (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k π)).op).hom).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N χ)) =
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N'))).inv (AddMonoidAlgebra.of' k N' (π χ)) := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
     (AddMonoidAlgebra.mapDomainAlgHom k k π).toRingHom))
     (AddMonoidAlgebra.of' k N χ))
  refine Eq.trans (Eq.symm this) ?_
  show (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N'))).inv.hom
     ((AddMonoidAlgebra.mapDomainAlgHom k k π) (AddMonoidAlgebra.of' k N χ)) = _
  congr 1
  simp [AddMonoidAlgebra.of'_apply]

end Helpers_lem_tzn1_qt_slice_torified_toroidal_restricted_action
