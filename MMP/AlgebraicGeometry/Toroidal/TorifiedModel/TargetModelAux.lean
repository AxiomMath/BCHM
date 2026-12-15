module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_model_torific_target`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_target` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_target

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



lemma gr_lift_comp_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) :
    (Algebra.GrothendieckAddGroup.lift f).comp Algebra.GrothendieckAddGroup.of = f := by
  rw [← Algebra.GrothendieckAddGroup.lift_symm_apply]
  exact Algebra.GrothendieckAddGroup.lift.symm_apply_apply f

lemma gr_hom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f g : Algebra.GrothendieckAddGroup M →+ G}
    (h : f.comp Algebra.GrothendieckAddGroup.of = g.comp Algebra.GrothendieckAddGroup.of) :
    f = g := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  simpa only [Algebra.GrothendieckAddGroup.lift_symm_apply] using h

lemma injective_lift_corestriction {E Q P : Type*} [AddCommMonoid E] [AddCommMonoid Q]
    [AddCommMonoid P] (θ : E →+ Q) (s : Q →+ P) (p : P →+ Q) (hsp : p.comp s = AddMonoidHom.id Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (G : AddSubmonoid (Algebra.GrothendieckAddGroup P))
    (hG : ∀ e, Algebra.GrothendieckAddGroup.of (s (θ e)) ∈ G) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := G)).comp
        (AddMonoidHom.codRestrict (Algebra.GrothendieckAddGroup.of.comp (s.comp θ)) G hG))) := by
  set θG := AddMonoidHom.codRestrict (Algebra.GrothendieckAddGroup.of.comp (s.comp θ)) G hG
    with hθG
  set L := Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := G)).comp θG) with hL
  set S := Algebra.GrothendieckAddGroup.lift (G.subtype) with hS
  set I := Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp s) with hI
  set F := Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp p) with hF
  have h1 : S.comp L = I.comp (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) := by
    apply gr_hom_ext
    rw [AddMonoidHom.comp_assoc, gr_lift_comp_of, AddMonoidHom.comp_assoc, gr_lift_comp_of,
      ← AddMonoidHom.comp_assoc, hS, gr_lift_comp_of, ← AddMonoidHom.comp_assoc, hI,
      gr_lift_comp_of]
    ext e
    simp [θG]
  have h2 : F.comp I = AddMonoidHom.id _ := by
    apply gr_hom_ext
    rw [AddMonoidHom.comp_assoc, hI, gr_lift_comp_of, ← AddMonoidHom.comp_assoc, hF,
      gr_lift_comp_of, AddMonoidHom.comp_assoc, hsp]
    rfl
  have hI' : Function.Injective I := Function.LeftInverse.injective (g := F) fun x => by
    simpa using DFunLike.congr_fun h2 x
  intro x y hxy
  have : (S.comp L) x = (S.comp L) y := by simp [hxy]
  rw [h1] at this
  exact hθ (hI' this)

lemma comp_corestriction_eq_zero {E Q P N : Type*} [AddCommMonoid E] [AddCommMonoid Q]
    [AddCommMonoid P] [AddCommGroup N] (θ : E →+ Q) (s : Q →+ P) (χ : P →+ N)
    (hχ : χ.comp (s.comp θ) = 0) (G : AddSubmonoid (Algebra.GrothendieckAddGroup P))
    (hG : ∀ e, Algebra.GrothendieckAddGroup.of (s (θ e)) ∈ G) :
    ((Algebra.GrothendieckAddGroup.lift χ).comp G.subtype).comp
      (AddMonoidHom.codRestrict (Algebra.GrothendieckAddGroup.of.comp (s.comp θ)) G hG) = 0 := by
  ext e
  have := DFunLike.congr_fun (gr_lift_comp_of χ) (s (θ e))
  simpa [← DFunLike.congr_fun hχ e] using this

lemma restr_top_injective' {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

theorem mem_aux' {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective' _ hO).eq_iff]


theorem appTop_mul_one {P Y Z : Scheme.{u}} (pr : P ⟶ Y) (F : P ⟶ Z)
    (x : Γ(Y, ⊤)) (w : Γ(Z, ⊤)) (hw : w = 1) :
    F.appTop w * pr.appTop x = pr.appTop x := by
  subst hw
  rw [map_one, one_mul]


end Helpers_lem_tzn1_qt_model_torific_target
