module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_normalized_blowup_action`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_normalized_blowup_action` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_normalized_blowup_action

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Limits
open Limits MonObj




section Scheme








end Scheme

section OverBase


attribute [local instance] Hom.group in
/-- The shearing morphism `(g, x) ↦ (g, g • x)` of `G ⊗ X` is an isomorphism for a group object
`G` acting on `X`, with inverse `(g, x) ↦ (g, g⁻¹ • x)`. -/
theorem isIso_lift_fst_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] :
    IsIso (lift (fst G X) (ModObj.smul (M := G) (X := X))) := by
  have key3 : ∀ {Y Z : C} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  refine ⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, key3, Category.id_comp, GrpObj.comp_inv, lift_fst, lift_snd,
        hs]
      exact inv_smul_smul _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Hom.smul_def]
      exact smul_inv_smul _ _

theorem smooth_snd_left_aux {S : Scheme.{u}} (V W : Over S) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (pullback.snd V.hom W.hom)
  infer_instance

/-- The square exhibiting `G ⊗ Q` as the fibre product of `G ⊗ X ⟶ X` and `Q ⟶ X`. -/
theorem isPullback_whiskerLeft_left_aux {S : Scheme.{u}} (G : Over S) {Q X : Over S}
    (j : Q ⟶ X) : IsPullback (G ◁ j).left (snd G Q).left (snd G X).left j.left := by
  refine IsPullback.of_right (h₁₂ := (fst G X).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_ ?_
  · have h1 : (G ◁ j).left ≫ (fst G X).left = (fst G Q).left :=
      congrArg Over.Hom.left (whiskerLeft_fst G j)
    rw [h1, Over.w j, Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  · exact congrArg Over.Hom.left (whiskerLeft_snd G j)
  · rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _




end OverBase

end Helpers_lem_tzn1_qt_normalized_blowup_action
