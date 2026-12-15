module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_submanifold_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_submanifold_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_submanifold_chart

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- A global section lying in the ideal sheaf `ofIdealTop (span G)` vanishes on the corresponding
closed subscheme. -/
lemma appTop_subschemeι_ofIdealTop_eq_zero {Y : Scheme.{u}} (G : Set Γ(Y, ⊤))
    {g : Γ(Y, ⊤)} (hg : g ∈ G) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).subschemeι.appTop g = 0 := by
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.span G) with hI
  refine (I.subscheme).IsSheaf.section_ext ?_
  intro x _
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι.base x))
      isOpen_univ
  refine ⟨I.subschemeι ⁻¹ᵁ U, le_top, hxU, ?_⟩
  have hmem : (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom g ∈ I.ideal ⟨U, hU⟩ := by
    rw [hI, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
  rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hmem
  have h1 := Scheme.Hom.naturality I.subschemeι (U := U) (U' := ⊤) (homOfLE (le_top)).op
  have h2 := congrArg (fun φ => φ.hom g) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [RingHom.mem_ker] at hmem
  rw [map_zero]
  rw [hmem] at h2
  exact h2.symm

/-- If a morphism kills the generators `G`, its kernel contains `ofIdealTop (span G)`. -/
lemma ofIdealTop_span_le_ker {X T : Scheme.{u}} (a : T ⟶ X) (G : Set Γ(X, ⊤))
    (h : ∀ g ∈ G, a.appTop g = 0) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span G) ≤ a.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  have h1 := Scheme.Hom.naturality a (U := U.1) (U' := ⊤) (homOfLE (le_top)).op
  have h2 := congrArg (fun φ => φ.hom g) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [SetLike.mem_coe, RingHom.mem_ker]
  have := h g hg
  rw [Scheme.Hom.appTop] at this
  rw [h2]
  erw [this]
  exact map_zero _

/-- Restricting an étale morphism `ψ' : X ⟶ 𝔸^m_S` to the closed subscheme `X_H` cut out by the
first `n` coordinates gives an étale morphism to `𝔸^{m-n}_S`, being the base change of `ψ'` along
the inclusion `𝔸^{m-n}_S ⟶ 𝔸^m_S` of `{z_1 = ⋯ = z_n = 0}`. -/
theorem exists_etale_restrict {S X : Scheme.{u}} {m n : ℕ} (hn : n ≤ m)
    (ψ' : X ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ'] (IH : X.IdealSheafData)
    (hH : IH = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin n ↦ ψ'.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)))) :
    ∃ ψH : IH.subscheme ⟶ 𝔸(ULift.{u} (Fin (m - n)); S),
      ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) =
        IH.subschemeι ≫ ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      (∀ j : Fin (m - n), ψH.appTop (AffineSpace.coord _ ⟨j⟩) =
        (IH.subschemeι ≫ ψ').appTop
          (AffineSpace.coord _ ⟨Fin.cast (Nat.add_sub_cancel' hn) (Fin.natAdd n j)⟩)) ∧
      Etale ψH := by
  subst hH
  set G : Set Γ(X, ⊤) := Set.range
    fun i : Fin n ↦ ψ'.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩) with hG
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.span G) with hI
  let e : ULift.{u} (Fin (m - n)) → ULift.{u} (Fin m) :=
    fun j => ⟨Fin.cast (Nat.add_sub_cancel' hn) (Fin.natAdd n j.down)⟩
  let v : ULift.{u} (Fin m) → Γ(𝔸(ULift.{u} (Fin (m - n)); S), ⊤) := fun i =>
    if h : n ≤ i.down.val then AffineSpace.coord S ⟨⟨i.down.val - n, by omega⟩⟩ else 0
  let j : 𝔸(ULift.{u} (Fin (m - n)); S) ⟶ 𝔸(ULift.{u} (Fin m); S) :=
    AffineSpace.homOfVector (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) v
  have hj_over : j ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = 𝔸(ULift.{u} (Fin (m - n)); S) ↘ S :=
    AffineSpace.homOfVector_over _ _
  have hj_coord : ∀ i, j.appTop (AffineSpace.coord S i) = v i :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ _
  have hv_lt : ∀ i : Fin n, v ⟨Fin.castLE hn i⟩ = 0 := by
    intro i
    simp only [v]
    rw [dif_neg]
    simp
  have hv_e : ∀ jj, v (e jj) = AffineSpace.coord S jj := by
    intro jj
    simp only [v, e]
    rw [dif_pos (by simp)]
    congr 2
    ext
    simp
  let ψH : I.subscheme ⟶ 𝔸(ULift.{u} (Fin (m - n)); S) :=
    AffineSpace.homOfVector (I.subschemeι ≫ ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S))
      (fun jj => (I.subschemeι ≫ ψ').appTop (AffineSpace.coord S (e jj)))
  have hψH_over : ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) =
      I.subschemeι ≫ ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) :=
    AffineSpace.homOfVector_over _ _
  have hψH_coord : ∀ jj, ψH.appTop (AffineSpace.coord S jj) =
      (I.subschemeι ≫ ψ').appTop (AffineSpace.coord S (e jj)) :=
    fun jj => AffineSpace.homOfVector_appTop_coord _ _ _
  have hvan : ∀ i : Fin n, (I.subschemeι ≫ ψ').appTop
      (AffineSpace.coord S ⟨Fin.castLE hn i⟩) = 0 := by
    intro i
    rw [Scheme.Hom.comp_appTop]
    exact appTop_subschemeι_ofIdealTop_eq_zero G ⟨i, rfl⟩
  have hcomm : I.subschemeι ≫ ψ' = ψH ≫ j := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp only [Category.assoc, hj_over, hψH_over]
    · rintro ⟨i⟩
      rw [Scheme.Hom.comp_appTop (ψH) j]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hj_coord]
      by_cases hi : n ≤ i.val
      · have : (⟨i⟩ : ULift.{u} (Fin m)) = e ⟨⟨i.val - n, by omega⟩⟩ := by
          simp only [e]
          congr 1
          ext
          simp
          omega
        rw [this, hv_e, hψH_coord]
      · have : (⟨i⟩ : ULift.{u} (Fin m)) = ⟨Fin.castLE hn ⟨i.val, by omega⟩⟩ := by
          congr 1
        rw [this, hv_lt, hvan]
        exact (map_zero _).symm
  refine ⟨ψH, hψH_over, fun jj => hψH_coord ⟨jj⟩, ?_⟩
  have hker : ∀ (T : Scheme.{u}) (a : T ⟶ X) (b : T ⟶ 𝔸(ULift.{u} (Fin (m - n)); S)),
      a ≫ ψ' = b ≫ j → I.subschemeι.ker ≤ a.ker := by
    intro T a b hab
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine ofIdealTop_span_le_ker a G ?_
    rintro _ ⟨i, rfl⟩
    have h1 := congrArg (fun φ => φ.appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩)) hab
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [hj_coord, hv_lt] at h1
    rw [h1, map_zero]
  have hP : IsPullback I.subschemeι ψH ψ' j := by
    refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm
      (fun s => IsClosedImmersion.lift I.subschemeι s.fst (hker _ _ _ s.condition)) ?_ ?_ ?_)
    · intro s
      exact IsClosedImmersion.lift_fac _ _ _
    · intro s
      have hl : IsClosedImmersion.lift I.subschemeι s.fst (hker _ _ _ s.condition) ≫
          I.subschemeι = s.fst := IsClosedImmersion.lift_fac _ _ _
      generalize IsClosedImmersion.lift I.subschemeι s.fst (hker _ _ _ s.condition) = l at hl ⊢
      have hc := s.condition
      refine AffineSpace.hom_ext ?_ ?_
      · have h1 := congrArg (· ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S)) hc
        simp only [Category.assoc, hj_over] at h1
        rw [Category.assoc, hψH_over, ← Category.assoc, hl]
        simpa only [Category.assoc] using h1
      · intro i
        have h1 := congrArg (fun φ => φ.appTop (AffineSpace.coord S (e i))) hc
        have h2 := congrArg (fun φ => φ.appTop (ψ'.appTop (AffineSpace.coord S (e i)))) hl
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2 ⊢
        rw [hψH_coord, hj_coord, hv_e] at *
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at *
        rw [h2, h1]
    · intro s l h1 h2
      rw [← cancel_mono I.subschemeι, h1, IsClosedImmersion.lift_fac]
  exact MorphismProperty.of_isPullback (P := @Etale) hP ‹Etale ψ'›

/-- If the preimage of an ideal sheaf `I` along a smooth morphism `h` is the preimage of a reduced
closed subscheme along a smooth morphism `k`, then so is the preimage of the radical of `I`. -/
theorem radical_comap_eq_of_comap_eq {X Y Z : Scheme.{u}} (I : Y.IdealSheafData)
    (Tb : TopologicalSpace.Closeds Z) (h : X ⟶ Y) [Smooth h] (k : X ⟶ Z) [Smooth k]
    (hJ : I.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k) :
    I.radical.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k := by
  have h1 : I.radical.comap h = Scheme.IdealSheafData.vanishingIdeal
      (⟨h.base ⁻¹' (I.support : Set Y), I.support.isClosed.preimage h.continuous⟩ :
        TopologicalSpace.Closeds X) := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := I)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _ _ rfl
  have h2 : (Scheme.IdealSheafData.vanishingIdeal Tb).comap k = Scheme.IdealSheafData.vanishingIdeal
      (⟨k.base ⁻¹' (Tb : Set Z), Tb.isClosed.preimage k.continuous⟩ :
        TopologicalSpace.Closeds X) :=
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth k Tb _ rfl
  rw [h1, h2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  have h3 : h.base ⁻¹' (I.support : Set Y) =
      k.base ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal Tb).support : Set Z) := by
    have := congrArg (fun J : X.IdealSheafData => (J.support : Set X)) hJ
    simp only [Scheme.IdealSheafData.support_comap] at this
    exact this
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h3
  exact h3

/-- The chart construction for an abstract model `𝔸^m_S` with a smooth map `qS : S ⟶ Z`, a
boundary `vanishingIdeal Tb` of `Z` and a structure map `prV : S ⟶ B`. -/
theorem exists_chart_subscheme_aux {W U S Z B : Scheme.{u}} (H DW : W.IdealSheafData)
    (h : H.subscheme) (cφ : U ⟶ W) [Etale cφ] {m n : ℕ} (hn : n ≤ m)
    (ψ0 : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ0] (qS : S ⟶ Z) [Smooth qS]
    (prV : S ⟶ B) (f : W ⟶ B) (T : Set B) (Tb : TopologicalSpace.Closeds Z)
    (hcomap : DW.comap cφ = ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
      ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0)
    (hpr : ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV = cφ ≫ f)
    (hT : Set.range (cφ ≫ f).base ⊆ T) (x : U) (hx : cφ.base x = H.subschemeι.base h)
    (Ux : U.Opens) (hxU : x ∈ Ux) (IH : Ux.toScheme.IdealSheafData)
    (hIH : H.comap (Ux.ι ≫ cφ) = IH)
    (hH : IH = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin n ↦ (Ux.ι ≫ ψ0).appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)))) :
    ∃ (φH : IH.subscheme ⟶ H.subscheme) (ψH : IH.subscheme ⟶ 𝔸(ULift.{u} (Fin (m - n)); S)),
      φH ≫ H.subschemeι = IH.subschemeι ≫ Ux.ι ≫ cφ ∧
      ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) =
        IH.subschemeι ≫ Ux.ι ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      (∀ j : Fin (m - n), ψH.appTop (AffineSpace.coord _ ⟨j⟩) =
        (IH.subschemeι ≫ Ux.ι ≫ ψ0).appTop
          (AffineSpace.coord _ ⟨Fin.cast (Nat.add_sub_cancel' hn) (Fin.natAdd n j)⟩)) ∧
      Etale φH ∧ h ∈ Set.range φH.base ∧
      Set.range (φH ≫ H.subschemeι ≫ f).base ⊆ T ∧
      Etale ψH ∧
      ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ prV = φH ≫ H.subschemeι ≫ f ∧
      (DW.comap H.subschemeι).radical.comap φH =
        ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
          ((𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS)).comap ψH := by
  subst hIH
  haveI : Etale (Ux.ι ≫ cφ) := inferInstance
  haveI : Etale (Ux.ι ≫ ψ0) := inferInstance
  obtain ⟨φH, hφH, hφH_eq⟩ : ∃ φH : (H.comap (Ux.ι ≫ cφ)).subscheme ⟶ H.subscheme,
      φH ≫ H.subschemeι = (H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι ≫ cφ ∧
      φH = (H.comapIso (Ux.ι ≫ cφ)).hom ≫ pullback.snd (Ux.ι ≫ cφ) H.subschemeι :=
    ⟨Scheme.IdealSheafData.subschemeMap _ H (Ux.ι ≫ cφ) (H.le_map_comap _),
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _,
      (Scheme.IdealSheafData.comapIso_hom_snd H (Ux.ι ≫ cφ)).symm⟩
  haveI hEφ : Etale φH := by rw [hφH_eq]; infer_instance
  obtain ⟨ψH, h1, h2, hEψ⟩ := exists_etale_restrict hn (Ux.ι ≫ ψ0) _ hH
  haveI := hEψ
  refine ⟨φH, ψH, hφH, by simpa only [Category.assoc] using h1, h2, hEφ, ?_, ?_, hEψ, ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := Ux.ι ≫ cφ)
      (g := H.subschemeι) (⟨x, hxU⟩ : Ux) h hx
    refine ⟨(H.comapIso (Ux.ι ≫ cφ)).inv y, ?_⟩
    rw [hφH_eq, Scheme.Hom.comp_apply]
    have hiso : (H.comapIso (Ux.ι ≫ cφ)).hom ((H.comapIso (Ux.ι ≫ cφ)).inv y) = y := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [hiso]
    exact hy
  · rw [← Category.assoc, hφH]
    refine Set.Subset.trans ?_ hT
    rintro _ ⟨z, rfl⟩
    exact ⟨Ux.ι ((H.comap (Ux.ι ≫ cφ)).subschemeι z), by simp [Scheme.Hom.comp_apply]⟩
  · have key := congrArg (fun t => (H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι ≫ t) hpr
    refine Eq.trans ((reassoc_of% h1) _) (Eq.trans ?_ ((reassoc_of% hφH) f).symm)
    first | exact key | simpa only [Category.assoc] using key
  · have hψ : ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS =
        ((H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS := by
      refine Eq.trans ((reassoc_of% h1) _) ?_
      simp only [Category.assoc]
    haveI : Smooth (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) := inferInstance
    have hJ : (DW.comap H.subschemeι).comap φH =
        (Scheme.IdealSheafData.vanishingIdeal Tb).comap
          (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) := by
      rw [hψ]
      calc (DW.comap H.subschemeι).comap φH
          = DW.comap (φH ≫ H.subschemeι) := (Scheme.IdealSheafData.comap_comp DW φH _).symm
        _ = DW.comap ((H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι ≫ cφ) := by rw [hφH]
        _ = (DW.comap cφ).comap ((H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι) := by
            rw [← Category.assoc]; exact Scheme.IdealSheafData.comap_comp DW _ cφ
        _ = (((Scheme.IdealSheafData.vanishingIdeal Tb).comap
              ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0).comap
                ((H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι) := by rw [hcomap]
        _ = (Scheme.IdealSheafData.vanishingIdeal Tb).comap
              (((H.comap (Ux.ι ≫ cφ)).subschemeι ≫ Ux.ι) ≫ ψ0 ≫
                (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS) := by
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
            simp only [Category.assoc]
    haveI hSφ : Smooth φH := inferInstance
    have hfin := radical_comap_eq_of_comap_eq (DW.comap H.subschemeι) Tb φH
      (ψH ≫ (𝔸(ULift.{u} (Fin (m - n)); S) ↘ S) ≫ qS) hJ
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hfin

end Helpers_lem_tzn1_submanifold_chart
