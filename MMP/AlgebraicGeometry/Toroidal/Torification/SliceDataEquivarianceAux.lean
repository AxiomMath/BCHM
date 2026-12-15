module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.BoundaryAux

/-!
Helpers of card `lem_tzn1_qt_torific_slice_data_equivariance`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_slice_data_equivariance` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_slice_data_equivariance

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



section Aux



theorem mem_support_ofIdealTop_comap_aux' {A X : Scheme.{u}} (I₀ : Ideal Γ(X, ⊤))
    (f : A ⟶ X) (a : A) : f a ∈ (Scheme.IdealSheafData.ofIdealTop I₀).support ↔
      a ∈ A.zeroLocus (↑(I₀.map f.appTop.hom) : Set Γ(A, ⊤)) := by
  have h1 : f a ∈ (Scheme.IdealSheafData.ofIdealTop I₀).support ↔
      f a ∈ X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop]
  rw [h1]
  have h2 : a ∈ f ⁻¹' X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) ↔ f a ∈ X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) :=
    Iff.rfl
  rw [← h2, Scheme.preimage_zeroLocus]
  have : (↑(I₀.map f.appTop.hom) : Set Γ(A, ⊤)) = ↑(Ideal.span (f.appTop.hom '' ↑I₀)) := rfl
  rw [this, Scheme.zeroLocus_span]
  rfl


end Aux

section Core




/-- The action `(h, (t, s)) ↦ (t, h · s)` of `H` on `T × Y` through the second factor. -/
noncomputable def actProd {S : Scheme.{u}} (H T Y : Over S) [MonObj H] [ModObj H Y] :
    H ⊗ (T ⊗ Y) ⟶ T ⊗ Y :=
  lift (snd H (T ⊗ Y) ≫ fst T Y)
    (lift (fst H (T ⊗ Y)) (snd H (T ⊗ Y) ≫ snd T Y) ≫ ModObj.smul (M := H) (X := Y))

/-- The map `(h, (t, y)) ↦ ρ(h) · a(t, y)`. -/
noncomputable def actDiag {S : Scheme.{u}} {H T Y Z : Over S} [MonObj H] [MonObj T]
    [ModObj T Z] (ρ : H ⟶ T) (a : T ⊗ Y ⟶ Z) : H ⊗ (T ⊗ Y) ⟶ Z :=
  lift (fst H (T ⊗ Y) ≫ ρ) (snd H (T ⊗ Y) ≫ a) ≫ ModObj.smul (M := T) (X := Z)

theorem lift_comp_actProd {S : Scheme.{u}} {H T Y : Over S} [MonObj H] [ModObj H Y]
    {Q : Over S} (h : Q ⟶ H) (t : Q ⟶ T) (s : Q ⟶ Y) :
    lift h (lift t s) ≫ actProd H T Y =
      lift t (lift h s ≫ ModObj.smul (M := H) (X := Y)) := by
  unfold actProd
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, comp_lift]
    simp

theorem lift_comp_actDiag {S : Scheme.{u}} {H T Y Z : Over S} [MonObj H] [MonObj T]
    [ModObj T Z] (ρ : H ⟶ T) (a : T ⊗ Y ⟶ Z) {Q : Over S} (h : Q ⟶ H) (t : Q ⟶ T)
    (s : Q ⟶ Y) :
    lift h (lift t s) ≫ actDiag ρ a =
      lift (h ≫ ρ) (lift t s ≫ a) ≫ ModObj.smul (M := T) (X := Z) := by
  unfold actDiag
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp



end Core

end Helpers_lem_tzn1_qt_torific_slice_data_equivariance
