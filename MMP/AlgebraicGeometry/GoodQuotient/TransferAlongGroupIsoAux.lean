module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_tower_transfer`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_tower_transfer` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_tower_transfer

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




lemma generic_left {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) (f g : P ⟶ Xs) (V : Xs.Opens)
    (x : Γ(Xs, V)) :
      ((ψ ≫ f).app V ≫ P'.presheaf.map (homOfLE (inf_le_left (b := (ψ ≫ g) ⁻¹ᵁ V))).op).hom x
        = (ψ.app (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V)).hom
          ((f.app V ≫ P.presheaf.map (homOfLE (inf_le_left (b := g ⁻¹ᵁ V))).op).hom x) := by
  have := congrArg (fun F => CommRingCat.Hom.hom F (f.app V x))
    (ψ.c.naturality (homOfLE (inf_le_left (b := g ⁻¹ᵁ V))).op)
  simp only [Scheme.Hom.comp_app]
  exact this.symm

lemma generic_right {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) (f g : P ⟶ Xs) (V : Xs.Opens)
    (x : Γ(Xs, V)) :
      ((ψ ≫ g).app V ≫ P'.presheaf.map (homOfLE (inf_le_right (a := (ψ ≫ f) ⁻¹ᵁ V))).op).hom x
        = (ψ.app (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V)).hom
          ((g.app V ≫ P.presheaf.map (homOfLE (inf_le_right (a := f ⁻¹ᵁ V))).op).hom x) := by
  have := congrArg (fun F => CommRingCat.Hom.hom F (g.app V x))
    (ψ.c.naturality (homOfLE (inf_le_right (a := f ⁻¹ᵁ V))).op)
  simp only [Scheme.Hom.comp_app]
  exact this.symm

lemma generic_iff {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) [IsIso ψ] (a a' pr pr' : _)
    (ha : a' = ψ ≫ a) (hp : pr' = ψ ≫ pr) (V : Xs.Opens) (x : Γ(Xs, V)) :
    (a'.app V ≫ P'.presheaf.map (homOfLE (inf_le_left (b := pr' ⁻¹ᵁ V))).op).hom x =
      (pr'.app V ≫ P'.presheaf.map (homOfLE (inf_le_right (a := a' ⁻¹ᵁ V))).op).hom x ↔
    (a.app V ≫ P.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ V))).op).hom x =
      (pr.app V ≫ P.presheaf.map (homOfLE (inf_le_right (a := a ⁻¹ᵁ V))).op).hom x := by
  subst ha hp
  rw [generic_left, generic_right]
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback (ψ.app _)).eq_iff

lemma c_eq_one {P S : Scheme.{u}} (O : P.Opens) (f : P ⟶ S) (e : Γ(S, ⊤))
    (he : e = 1) :
    P.presheaf.map (homOfLE (le_top (a := O))).op (f.appTop e) = 1 := by
  subst he
  simp

lemma of'_zero_eq_one {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  rw [this]
  simp

lemma mem_eqLocus_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B)
    (y : A) : y ∈ f.eqLocus g ↔ f y = g y := Iff.rfl


end Helpers_lem_tzn1_qt_tower_transfer
