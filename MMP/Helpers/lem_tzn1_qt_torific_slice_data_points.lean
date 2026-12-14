module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_torific_slice_data_points`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_slice_data_points` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_slice_data_points

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



theorem lift_one_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T X Q : C} [MonObj T] [ModObj T X] (x : Q ⟶ X) :
    lift (toUnit Q ≫ (MonObj.one : 𝟙_ C ⟶ T)) x ≫ ModObj.smul (M := T) (X := X) = x := by
  have h : (MonObj.one : 𝟙_ C ⟶ T) ▷ X ≫ ModObj.smul (M := T) (X := X) = (λ_ X).hom :=
    ModObj.one_smul (M := T) X
  have : lift (toUnit Q ≫ (MonObj.one : 𝟙_ C ⟶ T)) x
      = x ≫ (λ_ X).inv ≫ (MonObj.one : 𝟙_ C ⟶ T) ▷ X := by
    ext <;> simp
  rw [this]
  simp [h]

theorem isPullback_graph_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T A B : C} (e : 𝟙_ C ⟶ T) (f : A ⟶ B) :
    IsPullback (lift (toUnit A ≫ e) (𝟙 A)) f (T ◁ f) (lift (toUnit B ≫ e) (𝟙 B)) := by
  have w : lift (toUnit A ≫ e) (𝟙 A) ≫ T ◁ f = f ≫ lift (toUnit B ≫ e) (𝟙 B) := by
    ext <;> simp
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => s.fst ≫ snd _ _) ?_ ?_ ?_)
  · intro s
    have h := s.condition
    have h1 := congrArg (· ≫ fst _ _) h
    simp only [Category.assoc, whiskerLeft_fst, lift_fst] at h1
    have hu : s.fst ≫ snd T A ≫ toUnit A = s.snd ≫ toUnit B := Subsingleton.elim _ _
    ext
    · simp only [PullbackCone.mk_pt, Category.assoc, lift_fst]
      rw [h1, ← Category.assoc s.snd, ← hu]
      simp
    · simp
  · intro s
    have h := s.condition
    have := congrArg (· ≫ snd _ _) h
    simpa using this
  · intro s m h1 h2
    rw [← h1]; simp

end Helpers_lem_tzn1_qt_torific_slice_data_points
