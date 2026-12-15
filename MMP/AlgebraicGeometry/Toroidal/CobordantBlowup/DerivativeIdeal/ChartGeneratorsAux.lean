module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_cb_monomial_center_derivations_chart_generators`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_monomial_center_derivations_chart_generators` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite





/-- The inverse image of a reduced closed subscheme under a smooth morphism is reduced, so its
radical is itself. -/
theorem radical_comap_eq {W W' : Scheme.{u}} {DW : W.IdealSheafData}
    (hred : IsReduced DW.subscheme) (g : W' ⟶ W) [Smooth g] :
    (DW.comap g).radical = DW.comap g := by
  obtain ⟨T, e⟩ : ∃ T, DW = Scheme.IdealSheafData.vanishingIdeal T :=
    ⟨_, Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW _ rfl⟩
  subst e
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g T
    ⟨g.base ⁻¹' (T : Set W), T.isClosed.preimage g.continuous⟩ rfl]
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl

/-- Restriction of a section along `appIso` of an open immersion. -/
theorem appIso_hom_res {U : Scheme.{u}} (U₁ : U.Opens) (V : U.Opens)
    (h : U₁.ι ''ᵁ (U₁.ι ⁻¹ᵁ V) ≤ V) (a : Γ(U, V)) :
    (U₁.ι.appIso (U₁.ι ⁻¹ᵁ V)).hom (U.presheaf.map (homOfLE h).op a) = U₁.ι.app V a := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE]
  have := Scheme.Hom.map_appLE U₁.ι (U' := V) (U := U₁.ι ''ᵁ (U₁.ι ⁻¹ᵁ V)) (V := U₁.ι ⁻¹ᵁ V)
    (U₁.ι.preimage_image_eq _).ge (homOfLE h).op
  exact congrArg (fun m => (m.hom) a) this



/-- Naturality of the inverse of `appIso` for an open immersion. -/
theorem inv_appIso_res {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)) :
    (j.appIso V').inv (X.presheaf.map (homOfLE h).op a) =
      Y.presheaf.map (homOfLE (j.image_mono h)).op ((j.appIso V).inv a) := by
  have := Scheme.Hom.appIso_inv_naturality j (homOfLE h).op
  exact congrArg (fun m => m.hom a) this

/-- One summand of the expansion of a derivation of `𝒪_{W₁}` in terms of restrictions of
derivations of `𝒪_U`. -/
theorem term_identity {U S : Scheme.{u}} (W₁ U₁ : U.Opens) (g : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (R : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ g).c)
    (hR : ∀ (V : U₁.toScheme.Opens) (s : Γ(U₁.toScheme, V)),
      R.d (X := op V) s =
        (U₁.ι.appIso V).hom (D.d (X := op (U₁.ι ''ᵁ V)) ((U₁.ι.appIso V).inv s)))
    (b : Γ(W₁.toScheme, ⊤)) (V₀ : U₁.toScheme.Opens) (V₁ : W₁.toScheme.Opens)
    (h₀ : U₁.ι ''ᵁ V₀ ≤ W₁.ι ''ᵁ ⊤) (h₁ : U₁.ι ''ᵁ V₀ ≤ W₁.ι ''ᵁ V₁)
    (s t : Γ(U, W₁.ι ''ᵁ V₁))
    (ht : U.presheaf.map (homOfLE h₁).op t =
      D.d (X := op (U₁.ι ''ᵁ V₀)) (U.presheaf.map (homOfLE h₁).op s)) :
    U.presheaf.map (homOfLE h₁).op ((W₁.ι.appIso V₁).inv
        (W₁.toScheme.presheaf.map (homOfLE le_top : V₁ ⟶ ⊤).op b *
          (W₁.ι.appIso V₁).hom t)) =
      U.presheaf.map (homOfLE h₀).op ((W₁.ι.appIso ⊤).inv b) *
        (U₁.ι.appIso V₀).inv (R.d (X := op V₀)
          ((U₁.ι.appIso V₀).hom (U.presheaf.map (homOfLE h₁).op s))) := by
  rw [map_mul, Iso.hom_inv_id_apply, inv_appIso_res, map_mul, hR, Iso.hom_inv_id_apply]
  congr 1
  · rw [← CommRingCat.comp_apply, ← U.presheaf.map_comp]
    rfl
  · rw [ht]
    exact (Iso.hom_inv_id_apply (U₁.ι.appIso V₀) _).symm

end Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators
