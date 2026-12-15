module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_smooth_toroidal_translation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_smooth_toroidal_translation` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_smooth_toroidal_translation

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Translating the coordinates of `𝔸^ι_S` by constants pulled back from `S` is an
automorphism (its inverse translates by the opposite constants). -/
theorem isIso_translate {ι : Type u} (S : Scheme.{u}) (v : ι → Γ(S, ⊤)) :
    IsIso (AffineSpace.homOfVector (𝔸(ι; S) ↘ S)
      (fun j => AffineSpace.coord S j - (𝔸(ι; S) ↘ S).appTop.hom (v j) + 1)) := by
  let π : 𝔸(ι; S) ⟶ S := 𝔸(ι; S) ↘ S
  let τ : 𝔸(ι; S) ⟶ 𝔸(ι; S) := AffineSpace.homOfVector π
    (fun j => AffineSpace.coord S j - π.appTop.hom (v j) + 1)
  let τ' : 𝔸(ι; S) ⟶ 𝔸(ι; S) := AffineSpace.homOfVector π
    (fun j => AffineSpace.coord S j + π.appTop.hom (v j) - 1)
  have h1 : τ ≫ π = π := AffineSpace.homOfVector_over _ _
  have h1' : τ' ≫ π = π := AffineSpace.homOfVector_over _ _
  have h2 : ∀ j, τ.appTop.hom (AffineSpace.coord S j) =
      AffineSpace.coord S j - π.appTop.hom (v j) + 1 :=
    fun j => AffineSpace.homOfVector_appTop_coord _ _ _
  have h2' : ∀ j, τ'.appTop.hom (AffineSpace.coord S j) =
      AffineSpace.coord S j + π.appTop.hom (v j) - 1 :=
    fun j => AffineSpace.homOfVector_appTop_coord _ _ _
  have h3 : ∀ s : Γ(S, ⊤), τ.appTop.hom (π.appTop.hom s) = π.appTop.hom s := fun s => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1]
  have h3' : ∀ s : Γ(S, ⊤), τ'.appTop.hom (π.appTop.hom s) = π.appTop.hom s := fun s => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1']
  refine ⟨τ', ?_, ?_⟩
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1', h1, Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2', map_sub, map_add, h2, h3]
    simp only [map_one, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
    ring
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1, h1', Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, map_add, map_sub, h2', h3']
    simp only [map_one, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
    ring

/-- Evaluation of the pullback of a section at a point, in terms of the residue field map. -/
theorem residueFieldMap_evaluation {X Y : Scheme.{u}} (g : X ⟶ Y) (p : X)
    (s : Γ(Y, ⊤)) :
    g.residueFieldMap p (Y.evaluation ⊤ (g.base p) trivial s) =
      X.evaluation ⊤ p trivial (g.appTop.hom s) :=
  Scheme.Γevaluation_naturality_apply g p s

end Helpers_lem_tzn1_log_smooth_toroidal_translation
