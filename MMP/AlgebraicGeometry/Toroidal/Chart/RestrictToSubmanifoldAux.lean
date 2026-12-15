module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.ChartAux

/-!
Helpers of card `lem_tzn1_cb_submanifold_restricted_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_submanifold_restricted_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_submanifold_restricted_chart

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The chart construction for an abstract model `𝔸^m_S` with a smooth map `qS : S ⟶ Z`, a
boundary `vanishingIdeal Tb` of `Z` and a structure map `prV : S ⟶ B`, on the whole of `U`. -/
theorem exists_chart_subscheme_aux' {W U S Z B : Scheme.{u}} (H DW : W.IdealSheafData)
    (h : H.subscheme) (cφ : U ⟶ W) [Etale cφ] {m n : ℕ} (hn : n ≤ m)
    (ψ0 : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ0] (qS : S ⟶ Z) [Smooth qS]
    (prV : S ⟶ B) (f : W ⟶ B) (T : Set B) (Tb : TopologicalSpace.Closeds Z)
    (hcomap : DW.comap cφ = ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
      ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0)
    (hpr : ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV = cφ ≫ f)
    (hT : Set.range (cφ ≫ f).base ⊆ T) (x : U) (hx : cφ.base x = H.subschemeι.base h)
    (hH : H.comap cφ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin n ↦ ψ0.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)))) :
    ∃ (φH : (H.comap cφ).subscheme ⟶ H.subscheme)
      (ψH : (H.comap cφ).subscheme ⟶ 𝔸(ULift.{u} (Fin (m - n)); S)),
      φH ≫ H.subschemeι = (H.comap cφ).subschemeι ≫ cφ ∧
      ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) =
        (H.comap cφ).subschemeι ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      (∀ j : Fin (m - n), ψH.appTop (AffineSpace.coord _ ⟨j⟩) =
        ((H.comap cφ).subschemeι ≫ ψ0).appTop
          (AffineSpace.coord _ ⟨Fin.cast (Nat.add_sub_cancel' hn) (Fin.natAdd n j)⟩)) ∧
      Etale φH ∧ h ∈ Set.range φH.base ∧
      Set.range (φH ≫ H.subschemeι ≫ f).base ⊆ T ∧
      Etale ψH ∧
      ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ prV = φH ≫ H.subschemeι ≫ f ∧
      (DW.comap H.subschemeι).radical.comap φH =
        ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
          ((𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS)).comap ψH := by
  obtain ⟨φH, hφH, hφH_eq⟩ : ∃ φH : (H.comap cφ).subscheme ⟶ H.subscheme,
      φH ≫ H.subschemeι = (H.comap cφ).subschemeι ≫ cφ ∧
      φH = (H.comapIso cφ).hom ≫ pullback.snd cφ H.subschemeι :=
    ⟨Scheme.IdealSheafData.subschemeMap _ H cφ (H.le_map_comap _),
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _,
      (Scheme.IdealSheafData.comapIso_hom_snd H cφ).symm⟩
  haveI hEφ : Etale φH := by rw [hφH_eq]; infer_instance
  obtain ⟨ψH, h1, h2, hEψ⟩ :=
    Helpers_lem_tzn1_submanifold_chart.exists_etale_restrict hn ψ0 _ hH
  haveI := hEψ
  refine ⟨φH, ψH, hφH, h1, h2, hEφ, ?_, ?_, hEψ, ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := cφ)
      (g := H.subschemeι) x h hx
    refine ⟨(H.comapIso cφ).inv y, ?_⟩
    rw [hφH_eq, Scheme.Hom.comp_apply]
    have hiso : (H.comapIso cφ).hom ((H.comapIso cφ).inv y) = y := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [hiso]
    exact hy
  · rw [← Category.assoc, hφH]
    refine Set.Subset.trans ?_ hT
    rintro _ ⟨z, rfl⟩
    exact ⟨(H.comap cφ).subschemeι z, by simp [Scheme.Hom.comp_apply]⟩
  · have key := congrArg (fun t => (H.comap cφ).subschemeι ≫ t) hpr
    refine Eq.trans ((reassoc_of% h1) _) (Eq.trans ?_ ((reassoc_of% hφH) f).symm)
    first | exact key | simpa only [Category.assoc] using key
  · have hψ : ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS =
        (H.comap cφ).subschemeι ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS := by
      refine Eq.trans ((reassoc_of% h1) _) ?_
      simp only [Category.assoc]
    haveI : Smooth (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) := inferInstance
    have hJ : (DW.comap H.subschemeι).comap φH =
        (Scheme.IdealSheafData.vanishingIdeal Tb).comap
          (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) := by
      rw [hψ]
      calc (DW.comap H.subschemeι).comap φH
          = DW.comap (φH ≫ H.subschemeι) := (Scheme.IdealSheafData.comap_comp DW φH _).symm
        _ = DW.comap ((H.comap cφ).subschemeι ≫ cφ) := by rw [hφH]
        _ = (DW.comap cφ).comap ((H.comap cφ).subschemeι) :=
            Scheme.IdealSheafData.comap_comp DW _ cφ
        _ = (((Scheme.IdealSheafData.vanishingIdeal Tb).comap
              ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0).comap
                ((H.comap cφ).subschemeι) := by rw [hcomap]
        _ = (Scheme.IdealSheafData.vanishingIdeal Tb).comap
              ((H.comap cφ).subschemeι ≫ ψ0 ≫
                (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS) := by
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
            simp only [Category.assoc]
    haveI hSφ : Smooth φH := inferInstance
    have hfin := Helpers_lem_tzn1_submanifold_chart.radical_comap_eq_of_comap_eq
      (DW.comap H.subschemeι) Tb φH
      (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) hJ
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hfin

end Helpers_lem_tzn1_cb_submanifold_restricted_chart
