module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_al_full_pullback_torus_split`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_full_pullback_torus_split` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_full_pullback_torus_split

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj



theorem tensorμ_comp_fst {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (X Y : C) :
    tensorμ X Y X Y ≫ fst (X ⊗ X) (Y ⊗ Y) = (fst X Y ⊗ₘ fst X Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [tensorμ]
  · simp [tensorμ]

theorem tensorμ_comp_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (X Y : C) :
    tensorμ X Y X Y ≫ snd (X ⊗ X) (Y ⊗ Y) = (snd X Y ⊗ₘ snd X Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [tensorμ]
  · simp [tensorμ]

theorem mul_comp_fst {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T G : C} [MonObj T] [MonObj G] :
    μ[T ⊗ G] ≫ fst T G = (fst T G ⊗ₘ fst T G) ≫ μ[T] := by
  rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_fst, ← Category.assoc,
    tensorμ_comp_fst]

theorem mul_comp_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T G : C} [MonObj T] [MonObj G] :
    μ[T ⊗ G] ≫ snd T G = (snd T G ⊗ₘ snd T G) ≫ μ[G] := by
  rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_snd, ← Category.assoc,
    tensorμ_comp_snd]

theorem assocBraid_comp_fst {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (T' G E : C) :
    ((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫ fst (T' ⊗ E) G =
      fst T' G ▷ E := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem assocBraid_comp_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (T' G E : C) :
    ((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫ snd (T' ⊗ E) G =
      fst (T' ⊗ G) E ≫ snd T' G := by
  simp

theorem case_one_eq {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T T' E G : C} [MonObj T] [MonObj G]
    (κ : T' ⟶ T) (δ : E ⟶ T) :
    (((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ μ[T ⊗ G]) =
    (((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫
      (((κ ⊗ₘ δ) ≫ μ[T]) ⊗ₘ 𝟙 G)) := by
  apply CartesianMonoidalCategory.hom_ext
  · have e1 : ((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ (fst T G ⊗ₘ fst T G) =
        (fst T' G ≫ κ) ⊗ₘ δ := by
      rw [tensorHom_comp_tensorHom]; simp
    have e2 : fst T' G ▷ E ≫ (κ ⊗ₘ δ) = (fst T' G ≫ κ) ⊗ₘ δ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_fst, ← Category.assoc _ (fst T G ⊗ₘ fst T G), e1,
      Category.assoc, tensorHom_fst, ← Category.assoc ((α_ T' G E).hom ≫ _),
      assocBraid_comp_fst, ← Category.assoc, e2]
  · have e1 : ((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ (snd T G ⊗ₘ snd T G) =
        (snd T' G) ⊗ₘ (toUnit E ≫ η[G]) := by
      rw [tensorHom_comp_tensorHom]; simp
    have e3 : snd T' G ⊗ₘ (toUnit E ≫ η[G]) = (snd T' G ⊗ₘ toUnit E) ≫ G ◁ η[G] := by
      simp [MonoidalCategory.tensorHom_def]
    rw [Category.assoc, mul_comp_snd, ← Category.assoc _ (snd T G ⊗ₘ snd T G), e1, e3,
      Category.assoc, MonObj.mul_one, Category.assoc, tensorHom_snd,
      ← Category.assoc ((α_ T' G E).hom ≫ _), assocBraid_comp_snd]
    simp [rightUnitor_hom]

theorem case_two_eq {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T T' E G : C} [MonObj T] [MonObj G]
    (κ : T' ⟶ T) (δ : E ⟶ T) :
    ((lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ μ[T ⊗ G]) =
    ((α_ T' E G).inv ≫ (((κ ⊗ₘ δ) ≫ μ[T]) ⊗ₘ 𝟙 G)) := by
  apply CartesianMonoidalCategory.hom_ext
  · have e1 : (lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ (fst T G ⊗ₘ fst T G) =
        κ ⊗ₘ (fst E G ≫ δ) := by
      rw [tensorHom_comp_tensorHom]; simp
    have e2 : (α_ T' E G).inv ≫ fst (T' ⊗ E) G = T' ◁ fst E G := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have e3 : T' ◁ fst E G ≫ (κ ⊗ₘ δ) = κ ⊗ₘ (fst E G ≫ δ) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_fst, ← Category.assoc _ (fst T G ⊗ₘ fst T G), e1,
      Category.assoc, tensorHom_fst, ← Category.assoc ((α_ T' E G).inv), e2,
      ← Category.assoc, e3]
  · have e1 : (lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ (snd T G ⊗ₘ snd T G) =
        (toUnit T' ≫ η[G]) ⊗ₘ snd E G := by
      rw [tensorHom_comp_tensorHom]; simp
    have e3 : (toUnit T' ≫ η[G]) ⊗ₘ snd E G = (toUnit T' ⊗ₘ snd E G) ≫ (η[G] ▷ G) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_snd, ← Category.assoc _ (snd T G ⊗ₘ snd T G), e1, e3,
      Category.assoc, MonObj.one_mul]
    simp [leftUnitor_hom]

end Helpers_lem_tzn1_al_full_pullback_torus_split
