module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
Helpers of card `lem_tzn1_log_smooth_smooth_off_boundary`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_smooth_smooth_off_boundary` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_smooth_smooth_off_boundary

universe u

open CategoryTheory AlgebraicGeometry




/-- A morphism is smooth as soon as every point has an open neighbourhood on which it is smooth. -/
theorem smooth_of_forall_exists_opens {X Y : Scheme.{u}} (g : X ⟶ Y)
    (H : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Smooth (V.ι ≫ g)) : Smooth g := by
  choose V hxV hV using H
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) (f := g) V
    (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩)).2 hV

/-- Descent of smoothness along an étale morphism: if `h : X ⟶ Y` is étale and `h ≫ g` is smooth,
then `g` is smooth on an open subscheme of `Y` containing the image of `h`. -/
theorem exists_opens_smooth_of_etale_comp {X Y B : Scheme.{u}} (g : Y ⟶ B) (h : X ⟶ Y)
    [Etale h] [Smooth (h ≫ g)] :
    ∃ V : Y.Opens, Set.range h.base ⊆ V ∧ Smooth (V.ι ≫ g) := by
  have : UniversallyOpen h := UniversallyOpen.of_flat h
  let V : Y.Opens := ⟨_, h.isOpenMap _ (⊤ : X.Opens).2⟩
  have e : (⊤ : X.Opens) ≤ h ⁻¹ᵁ V := fun z hz => ⟨z, hz, rfl⟩
  have hf : h.resLE V ⊤ e ≫ V.ι = (⊤ : X.Opens).ι ≫ h := Scheme.Hom.resLE_comp_ι _ _
  have : Surjective (h.resLE V ⊤ e) :=
    ⟨fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, Subtype.ext (by simp)⟩⟩
  have : Smooth (h.resLE V ⊤ e ≫ V.ι ≫ g) := by
    rw [← Category.assoc, hf, Category.assoc]
    infer_instance
  refine ⟨V, ?_, Stacks.Smooth.smooth_of_comp_surjective_smooth (h.resLE V ⊤ e) (V.ι ≫ g)⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨z, trivial, rfl⟩

/-- Restricting a chart to the complement of the boundary: if `φ : U ⟶ W` and `ψ : U ⟶ M` are
étale, `ψ ≫ P₁ ≫ P₂ ≫ Vi = φ ≫ f`, the pullbacks of the boundaries agree and `P₁ ≫ P₂` is smooth
off the boundary of `M`, then `f ∘ φ` is smooth on `φ⁻¹(W ∖ D_W)`. -/
theorem smooth_restrict_compl_of_chart {U M Vs W B : Scheme.{u}} (φ : U ⟶ W) [Etale φ]
    (ψ : U ⟶ M) [Etale ψ] {N : Scheme.{u}} (P₁ : M ⟶ N) (P₂ : N ⟶ Vs) (Vi : Vs ⟶ B) [Smooth Vi]
    (f : W ⟶ B) (hcomp : ψ ≫ P₁ ≫ P₂ ≫ Vi = φ ≫ f) (DW : W.IdealSheafData)
    (DM : M.IdealSheafData) (hD : DW.comap φ = DM.comap ψ)
    (hM : Smooth (Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂)) :
    Smooth (Scheme.Opens.ι (φ ⁻¹ᵁ DW.support.compl) ≫ φ ≫ f) := by
  have hle : φ ⁻¹ᵁ DW.support.compl ≤ ψ ⁻¹ᵁ DM.support.compl := by
    intro u hu
    have h1 : u ∉ (DW.comap φ).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hu
    rw [hD, Scheme.IdealSheafData.support_comap] at h1
    exact h1
  have hι := Scheme.Hom.resLE_comp_ι ψ hle
  rw [← hcomp, ← Category.assoc _ ψ, ← hι]
  simp only [Category.assoc]
  haveI : Smooth (ψ.resLE DM.support.compl (φ ⁻¹ᵁ DW.support.compl) hle) := inferInstance
  have : Smooth (Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂ ≫ Vi) := by
    have : Smooth ((Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂) ≫ Vi) := inferInstance
    simpa only [Category.assoc] using this
  infer_instance

end Helpers_lem_tzn1_log_smooth_smooth_off_boundary
