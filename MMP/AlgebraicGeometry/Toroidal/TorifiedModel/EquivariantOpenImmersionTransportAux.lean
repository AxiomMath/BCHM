module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_model_torific_conclusion_transport`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_conclusion_transport` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_conclusion_transport

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



/-- Transport of a module structure along an isomorphism. -/
@[instance_reducible] def modObjOfIso {C : Type*} [Category C] [MonoidalCategory C]
    {A X Y : C} [MonObj A] [ModObj A Y] (e : X ≅ Y) : ModObj A X where
  smul := A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv
  one_smul := by
    have h : (MonObj.one : 𝟙_ C ⟶ A) ▷ Y ≫ ModObj.smul (M := A) (X := Y) = (λ_ Y).hom :=
      ModObj.one_smul (M := A) (X := Y)
    change (MonObj.one : 𝟙_ C ⟶ A) ▷ X ≫
      (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) = (λ_ X).hom
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp
  mul_smul := by
    have h : (MonObj.mul : A ⊗ A ⟶ A) ▷ Y ≫ ModObj.smul (M := A) (X := Y) =
        (α_ A A Y).hom ≫ A ◁ ModObj.smul (M := A) (X := Y) ≫ ModObj.smul (M := A) (X := Y) :=
      ModObj.mul_smul (M := A) (X := Y)
    change (MonObj.mul : A ⊗ A ⟶ A) ▷ X ≫
      (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) = (α_ A A X).hom ≫
        A ◁ (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) ≫
          (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv)
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp

lemma isModHom_modObjOfIso_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A X Y : C} [MonObj A] [ModObj A Y] (e : X ≅ Y) :
    letI := modObjOfIso (A := A) e
    IsModHom A e.hom := by
  letI := modObjOfIso (A := A) e
  refine ⟨?_⟩
  change (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) ≫ e.hom =
    A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y)
  simp

end Helpers_lem_tzn1_qt_model_torific_conclusion_transport
