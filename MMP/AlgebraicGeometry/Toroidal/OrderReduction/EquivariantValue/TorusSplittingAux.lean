module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_al_equivariant_splitting`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_equivariant_splitting` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_equivariant_splitting

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj



section Aux

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G] {X : C} [ModObj G X]

lemma smul_smul_aux {A : C} (a c : A ⟶ G) (b : A ⟶ X) :
    lift a (lift c b ≫ γ[G, X]) ≫ γ[G, X] = lift (lift a c ≫ μ[G]) b ≫ γ[G, X] := by
  have h := ModObj.mul_smul (M := G) X
  have h' : μ[G] ▷ X ≫ γ[G, X] = (α_ G G X).hom ≫ G ◁ γ[G, X] ≫ γ[G, X] := h
  have : lift (lift a c ≫ μ[G]) b = lift (lift a c) b ≫ μ[G] ▷ X := by simp
  rw [this, Category.assoc, h']
  have e : lift (lift a c) b ≫ (α_ G G X).hom = lift a (lift c b) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e, Category.assoc]
  simp [← Category.assoc]

lemma one_smul_aux {A : C} (b : A ⟶ X) :
    lift (toUnit A ≫ η[G]) b ≫ γ[G, X] = b := by
  have h : η[G] ▷ X ≫ γ[G, X] = (λ_ X).hom := ModObj.one_smul (M := G) X
  have : lift (toUnit A ≫ η[G]) b = b ≫ (λ_ X).inv ≫ η[G] ▷ X := by
    ext <;> simp
  rw [this]; simp [h]

lemma lift_inv_mul_aux {A : C} (a : A ⟶ G) :
    lift (a ≫ ι[G]) a ≫ μ[G] = toUnit A ≫ η[G] := by
  calc lift (a ≫ ι[G]) a ≫ μ[G] = a ≫ lift ι[G] (𝟙 G) ≫ μ[G] := by simp
    _ = _ := by rw [GrpObj.left_inv]; simp

lemma lift_mul_inv_aux {A : C} (a : A ⟶ G) :
    lift a (a ≫ ι[G]) ≫ μ[G] = toUnit A ≫ η[G] := by
  calc lift a (a ≫ ι[G]) ≫ μ[G] = a ≫ lift (𝟙 G) ι[G] ≫ μ[G] := by simp
    _ = _ := by rw [GrpObj.right_inv]; simp

end Aux

end Helpers_lem_tzn1_al_equivariant_splitting
