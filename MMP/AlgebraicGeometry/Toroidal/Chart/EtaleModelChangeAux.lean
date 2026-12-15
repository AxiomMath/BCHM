module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_centred_chart_model_change`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_model_change` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_model_change

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




theorem pr_aux {U' U W M₀ M Mt M' B : Scheme.{u}} (γ : U' ⟶ U) (φ : U ⟶ W) (f : W ⟶ B)
    (ψ : U ⟶ M) (a : M ⟶ B) (h : ψ ≫ a = φ ≫ f) (s : U' ⟶ Mt) (ν : Mt ⟶ M') (a' : M' ⟶ B)
    (κ : Mt ⟶ M₀) (ι : M₀ ⟶ M) (hν : ν ≫ a' = κ ≫ ι ≫ a) (hγψ : γ ≫ ψ = s ≫ κ ≫ ι) :
    (s ≫ ν) ≫ a' = (γ ≫ φ) ≫ f := by
  calc (s ≫ ν) ≫ a' = s ≫ κ ≫ ι ≫ a := by rw [Category.assoc, hν]
    _ = (s ≫ κ ≫ ι) ≫ a := by simp only [Category.assoc]
    _ = (γ ≫ ψ) ≫ a := by rw [hγψ]
    _ = (γ ≫ φ) ≫ f := by rw [Category.assoc, h, Category.assoc]

theorem range_aux {X Y Z B : Scheme.{u}} (V' : B.Opens) (g : X ⟶ Y) (a₁ : Y ⟶ Z) (a₂ : Z ⟶ V'.toScheme)
    (p : X ⟶ B) (e : g ≫ a₁ ≫ a₂ ≫ V'.ι = p) :
    Set.range p.base ⊆ (V' : Set B) := by
  subst e
  rintro b ⟨y, rfl⟩
  exact (a₂.base (a₁.base (g.base y))).2

theorem comap_aux {U' U W M₀ M Mt M' : Scheme.{u}} (γ : U' ⟶ U) (φ : U ⟶ W)
    (ψ : U ⟶ M) (s : U' ⟶ Mt) (κ : Mt ⟶ M₀) (ι : M₀ ⟶ M) (ν : Mt ⟶ M')
    (DW : W.IdealSheafData) (DM : M.IdealSheafData) (DM' : M'.IdealSheafData)
    (hc : DW.comap φ = DM.comap ψ) (hbd : DM'.comap ν = DM.comap (κ ≫ ι))
    (hγψ : γ ≫ ψ = s ≫ κ ≫ ι) : DW.comap (γ ≫ φ) = DM'.comap (s ≫ ν) := by
  calc DW.comap (γ ≫ φ) = (DW.comap φ).comap γ := Scheme.IdealSheafData.comap_comp _ _ _
    _ = (DM.comap ψ).comap γ := by rw [hc]
    _ = DM.comap (γ ≫ ψ) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = DM.comap (s ≫ κ ≫ ι) := by rw [hγψ]
    _ = (DM.comap (κ ≫ ι)).comap s := Scheme.IdealSheafData.comap_comp _ _ _
    _ = (DM'.comap ν).comap s := by rw [hbd]
    _ = DM'.comap (s ≫ ν) := (Scheme.IdealSheafData.comap_comp _ _ _).symm

end Helpers_lem_tzn1_centred_chart_model_change
