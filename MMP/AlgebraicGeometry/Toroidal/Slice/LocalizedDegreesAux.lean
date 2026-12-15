module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_slice_pullback_localized_degrees`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_pullback_localized_degrees` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_pullback_localized_degrees

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite




section Aux


lemma res_app_nat {X Y : Scheme.{u}} (a : Y ⟶ X) (V : X.Opens) (O : Y.Opens)
    (h : O ≤ a ⁻¹ᵁ V) (x : Γ(X, ⊤)) :
    (a.app V ≫ Y.presheaf.map (homOfLE h).op) (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x) =
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (a.appTop x) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := ConcreteCategory.congr_hom this x
  simp only [CommRingCat.comp_apply] at h2 ⊢
  rw [h2, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
  rfl

lemma restrict_injective_of_eq_top {Z : Scheme.{u}} {U : Z.Opens} (h : U = ⊤) :
    Function.Injective (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst h
  have : (homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact Function.injective_id

lemma top_iff {X Y : Scheme.{u}} (a pr : Y ⟶ X) (c0 : Γ(Y, ⊤)) (x : Γ(X, ⊤)) :
    (a.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      Y.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0 *
        (pr.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) = ⊤ := by simp
  constructor
  · intro h
    refine restrict_injective_of_eq_top hO ?_
    simp only [map_mul]
    exact h
  · intro h
    have := congrArg (Y.presheaf.map (homOfLE (le_top : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) ≤ ⊤)).op) h
    simp only [map_mul] at this
    exact this

lemma mem_basicOpen_iff_aux {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (a pr : Y ⟶ X)
    (c0 : Γ(Y, ⊤)) (g : Γ(X, ⊤)) (hg : a.appTop g = pr.appTop g) (V : X.Opens)
    (hV : V = X.basicOpen g) (s : Γ(X, V)) :
    ((a.app V ≫ Y.presheaf.map (homOfLE (inf_le_left :
        a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op) s =
      Y.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op c0 *
        (pr.app V ≫ Y.presheaf.map (homOfLE (inf_le_right :
          a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op) s) ↔
    ∃ b : Γ(X, ⊤), a.appTop b = c0 * pr.appTop b ∧ ∃ n : ℕ,
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op b =
        s * X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g ^ n := by
  subst hV
  obtain ⟨h, hh⟩ : ∃ h : Γ(Y, ⊤), h = pr.appTop g := ⟨_, rfl⟩
  have hOa : a ⁻¹ᵁ X.basicOpen g = Y.basicOpen h := by
    rw [Scheme.preimage_basicOpen_top, hg, hh]
  have hOp : pr ⁻¹ᵁ X.basicOpen g = Y.basicOpen h := by
    rw [Scheme.preimage_basicOpen_top, hh]
  set O : Y.Opens := a ⁻¹ᵁ X.basicOpen g ⊓ pr ⁻¹ᵁ X.basicOpen g with hO
  have hO1 : O ≤ Y.basicOpen h := inf_le_left.trans hOa.le
  have hO2 : Y.basicOpen h ≤ O := le_inf hOa.ge hOp.ge
  have hga := res_app_nat a (X.basicOpen g) O inf_le_left g
  have hgp := res_app_nat pr (X.basicOpen g) O inf_le_right g
  rw [hg, ← hh] at hga
  rw [← hh] at hgp
  have hunit : IsUnit (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) := by
    have u : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) :=
      RingedSpace.isUnit_res_basicOpen Y.toRingedSpace h
    have e : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h =
        (Y.presheaf.map (homOfLE hO1).op) (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) := by
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
    rw [e]
    exact u.map (Y.presheaf.map (homOfLE hO1).op).hom
  constructor
  · intro E
    haveI := (isAffineOpen_top X).isLocalization_basicOpen g
    obtain ⟨⟨b0, ⟨_, n, rfl⟩⟩, hb0⟩ := IsLocalization.surj (Submonoid.powers g) s
    have hb0' : X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op b0 =
        s * X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op g ^ n := by
      have := hb0.symm
      rw [map_pow] at this
      exact this
    obtain ⟨t, ht⟩ : ∃ t : Γ(Y, ⊤), t = a.appTop b0 - c0 * pr.appTop b0 := ⟨_, rfl⟩
    have ha0 := res_app_nat a (X.basicOpen g) O inf_le_left b0
    have hp0 := res_app_nat pr (X.basicOpen g) O inf_le_right b0
    have ht0 : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op t = 0 := by
      rw [ht, map_sub, map_mul, ← ha0, ← hp0, hb0']
      simp only [map_mul, map_pow]
      rw [hga, hgp, E]
      ring
    have ht1 : Y.presheaf.map (homOfLE (le_top : Y.basicOpen h ≤ ⊤)).op t = 0 := by
      have : Y.presheaf.map (homOfLE (le_top : Y.basicOpen h ≤ ⊤)).op t =
          Y.presheaf.map (homOfLE hO2).op (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op t) := by
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
      rw [this, ht0, map_zero]
    haveI := (isAffineOpen_top Y).isLocalization_basicOpen h
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers h) Γ(Y, Y.basicOpen h) t).1 ht1
    simp only at hj
    rw [ht] at hj
    refine ⟨g ^ j * b0, ?_, n + j, ?_⟩
    · rw [map_mul, map_mul, map_pow, map_pow, hg, ← hh]
      linear_combination hj
    · rw [map_mul, map_pow, hb0']
      ring
  · rintro ⟨b, hb, n, hbn⟩
    have hb1 := res_app_nat a (X.basicOpen g) O inf_le_left b
    have hb2 := res_app_nat pr (X.basicOpen g) O inf_le_right b
    have e1 : (a.app (X.basicOpen g) ≫
        Y.presheaf.map (homOfLE (inf_le_left : O ≤ a ⁻¹ᵁ X.basicOpen g)).op) s *
        (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) ^ n =
        Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (a.appTop b) := by
      rw [← hb1, hbn, ← hga]
      simp only [map_mul, map_pow]
    have e2 : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c0 *
        (pr.app (X.basicOpen g) ≫
          Y.presheaf.map (homOfLE (inf_le_right : O ≤ pr ⁻¹ᵁ X.basicOpen g)).op) s *
        (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) ^ n =
        Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c0 *
          Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (pr.appTop b) := by
      rw [← hb2, hbn, ← hgp]
      simp only [map_mul, map_pow]
      ring
    refine sub_eq_zero.1 (((hunit.pow n).mul_left_eq_zero).1 ?_)
    rw [sub_mul, e1, e2, hb, map_mul, sub_self]

end Aux

end Helpers_lem_tzn1_qt_slice_pullback_localized_degrees
