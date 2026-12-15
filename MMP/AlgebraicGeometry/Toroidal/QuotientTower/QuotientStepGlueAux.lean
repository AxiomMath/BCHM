module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_tower_quotient_step_glue`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_tower_quotient_step_glue` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_tower_quotient_step_glue

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

  Opposite Limits



section GlueAux

/-- Morphisms out of the members of a family of opens of `X'` that cover `X'` and agree on the
pairwise intersections glue to a unique morphism on `X'`. -/
theorem glue_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (f : ∀ j, (D j).toScheme ⟶ R) (hcov : ∀ x : X', ∃ j, x ∈ D j)
    (hc : ∀ i j, X'.homOfLE (inf_le_left : D i ⊓ D j ≤ D i) ≫ f i =
      X'.homOfLE (inf_le_right : D i ⊓ D j ≤ D j) ≫ f j) :
    ∃ π' : X' ⟶ R, (∀ j, (D j).ι ≫ π' = f j) ∧
      ∀ π'' : X' ⟶ R, (∀ j, (D j).ι ≫ π'' = f j) → π'' = π' := by
  let 𝒰 : X'.OpenCover := Scheme.Cover.mkOfCovers J (fun j => (D j).toScheme) (fun j => (D j).ι)
    (fun x => by obtain ⟨j, hj⟩ := hcov x; exact ⟨j, ⟨x, hj⟩, rfl⟩)
  have hglue : ∀ i j : J,
      Limits.pullback.fst (D i).ι (D j).ι ≫ f i = Limits.pullback.snd (D i).ι (D j).ι ≫ f j := by
    intro i j
    have hp := isPullback_opens_inf (D i) (D j)
    refine (cancel_epi hp.isoPullback.hom).1 ?_
    have e1 : hp.isoPullback.hom ≫ Limits.pullback.fst (D i).ι (D j).ι =
        X'.homOfLE inf_le_left := hp.isoPullback_hom_fst
    have e2 : hp.isoPullback.hom ≫ Limits.pullback.snd (D i).ι (D j).ι =
        X'.homOfLE inf_le_right := hp.isoPullback_hom_snd
    rw [← Category.assoc, e1, ← Category.assoc, e2]
    exact hc i j
  exact ⟨𝒰.glueMorphisms f hglue, fun j => 𝒰.ι_glueMorphisms f hglue j,
    fun π'' h => 𝒰.hom_ext _ _ (fun j => (h j).trans (𝒰.ι_glueMorphisms f hglue j).symm)⟩

/-- Two morphisms out of `X'` agree if they agree on the members of a family of opens covering
`X'`. -/
theorem hom_ext_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (hcov : ∀ x : X', ∃ j, x ∈ D j) (g₁ g₂ : X' ⟶ R)
    (h : ∀ j, (D j).ι ≫ g₁ = (D j).ι ≫ g₂) : g₁ = g₂ := by
  let 𝒰 : X'.OpenCover := Scheme.Cover.mkOfCovers J (fun j => (D j).toScheme) (fun j => (D j).ι)
    (fun x => by obtain ⟨j, hj⟩ := hcov x; exact ⟨j, ⟨x, hj⟩, rfl⟩)
  exact 𝒰.hom_ext _ _ h

/-- If a morphism `π'` restricts on each member of a covering family of opens to `F j`, then the
preimage of `U` is `W` as soon as it is so on every member. -/
theorem preimage_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (F : ∀ j, (D j).toScheme ⟶ R) (π' : X' ⟶ R) (hπ' : ∀ j, (D j).ι ≫ π' = F j)
    (hcov : ∀ x : X', ∃ j, x ∈ D j) (U : R.Opens) (W : X'.Opens)
    (h : ∀ j, F j ⁻¹ᵁ U = (D j).ι ⁻¹ᵁ W) : π' ⁻¹ᵁ U = W := by
  apply SetLike.ext
  intro x
  obtain ⟨j, hj⟩ := hcov x
  have e1 : π' x = F j ⟨x, hj⟩ := by
    rw [← hπ' j]
    rfl
  have h4 : F j ⟨x, hj⟩ ∈ U ↔ x ∈ W :=
    Eq.to_iff (congrArg (fun V : (D j).toScheme.Opens => (⟨x, hj⟩ : (D j).toScheme) ∈ V) (h j))
  show π' x ∈ U ↔ x ∈ W
  rw [e1]
  exact h4

end GlueAux

end Helpers_lem_tzn1_qt_tower_quotient_step_glue
