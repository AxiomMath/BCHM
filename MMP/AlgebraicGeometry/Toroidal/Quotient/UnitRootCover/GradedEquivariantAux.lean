module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_graded_equivariant`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_graded_equivariant` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_graded_equivariant

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




lemma restrict_injective_of_eq_top {Z : Scheme.{u}} {U : Z.Opens} (h : U = ⊤) :
    Function.Injective (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst h
  have : (homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact Function.injective_id

lemma eq_of_closure_eq_top {R T : Type*} [CommRing R] [CommRing T] (f g : R →+* T)
    (U : Set R) (hU : Subring.closure U = ⊤) (h : ∀ x ∈ U, f x = g x) : f = g := by
  have hle : Subring.closure U ≤ RingHom.eqLocus f g :=
    Subring.closure_le.2 (fun y hy => h y hy)
  rw [hU] at hle
  exact RingHom.ext fun x => hle (Subring.mem_top x)

lemma appTop_whiskerLeft_fst {B : Scheme.{u}} (G : Over B) {Y X : Over B} (φ : Y ⟶ X)
    (y : Γ(G.left, ⊤)) :
    (G ◁ φ).left.appTop ((fst G X).left.appTop y) = (fst G Y).left.appTop y := by
  have := congrArg Over.Hom.left (whiskerLeft_fst G φ)
  rw [Over.comp_left] at this
  rw [← this]
  rfl

lemma appTop_whiskerLeft_snd {B : Scheme.{u}} (G : Over B) {Y X : Over B} (φ : Y ⟶ X)
    (y : Γ(X.left, ⊤)) :
    (G ◁ φ).left.appTop ((snd G X).left.appTop y) = (snd G Y).left.appTop (φ.left.appTop y) := by
  have := congrArg Over.Hom.left (whiskerLeft_snd G φ)
  rw [Over.comp_left, Over.comp_left] at this
  have h2 := congrArg (fun f => (Scheme.Hom.appTop f).hom y) this
  exact h2

lemma appTop_apply_structure {B : Scheme.{u}} {P X : Over B} (ψ : P ⟶ X)
    (c : Γ(B, ⊤)) : ψ.left.appTop (X.hom.appTop c) = P.hom.appTop c := by
  rw [← Over.w ψ]
  rfl


end Helpers_lem_tzn1_qt_drop_units_graded_equivariant
