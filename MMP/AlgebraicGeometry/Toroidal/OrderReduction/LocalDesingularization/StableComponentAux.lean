module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_al_local_desingularization_stable_component`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_local_desingularization_stable_component` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_local_desingularization_stable_component

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group




section Aux

/-- If the fibres of `pr` over the points of a closed subset `Z` of an open set `S` are
preconnected, `Z` is open in `S`, `act` and `pr` have the same preimage of `S`, and every fibre
of `pr` over `Z` contains a point which `act` maps to the same point, then
`pr⁻¹(Z) ⊆ act⁻¹(Z)`. -/
theorem preimage_subset_of_fibres {P W : Type*} [TopologicalSpace P] [TopologicalSpace W]
    (act pr : P → W) (hact : Continuous act) (S Z : Set W) (hZc : IsClosed Z) (hZS : Z ⊆ S)
    (hZ : IsOpen ((↑) ⁻¹' Z : Set S)) (hV : act ⁻¹' S = pr ⁻¹' S)
    (hfib : ∀ w ∈ Z, _root_.IsPreconnected (pr ⁻¹' {w}))
    (hsec : ∀ w ∈ Z, ∃ y, pr y = w ∧ act y = w) :
    pr ⁻¹' Z ⊆ act ⁻¹' Z := by
  intro y hy
  have hw : pr y ∈ Z := hy
  have hg : Continuous (S.restrictPreimage act) := hact.restrictPreimage
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hZ.preimage hg)
  have hOV : ∀ x, x ∈ act ⁻¹' S → (x ∈ O ↔ act x ∈ Z) := by
    intro x hx
    have := congrArg (fun T : Set (act ⁻¹' S) => (⟨x, hx⟩ : act ⁻¹' S) ∈ T) hOe
    simpa using this
  have hFV : ∀ x, pr x = pr y → x ∈ act ⁻¹' S := by
    intro x hx
    rw [hV]
    exact hZS (hx ▸ hw)
  obtain ⟨y₁, h1, h2⟩ := hsec _ hw
  have hcov : (pr ⁻¹' {pr y}) ⊆ O ∪ (act ⁻¹' Z)ᶜ := by
    intro x hx
    by_cases h : act x ∈ Z
    · exact Or.inl ((hOV x (hFV x hx)).2 h)
    · exact Or.inr h
  have hdis : (pr ⁻¹' {pr y}) ∩ (O ∩ (act ⁻¹' Z)ᶜ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxO, hxv⟩
    exact hxv ((hOV x (hFV x hx)).1 hxO)
  have key : (pr ⁻¹' {pr y}) ⊆ O := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 (hfib _ hw)) O (act ⁻¹' Z)ᶜ hO
      (hZc.preimage hact).isOpen_compl hcov hdis with h | h
    · exact h
    · have : act y₁ ∈ Z := by rw [h2]; exact h1 ▸ hw
      exact absurd this (h h1)
  exact (hOV y (hFV y rfl)).1 (key rfl)

/-- The fibres of a geometrically connected morphism are preconnected. -/
theorem isPreconnected_fibre {P W : Scheme.{u}} (f : P ⟶ W) [GeometricallyConnected f]
    (w : W) : _root_.IsPreconnected (f ⁻¹' {w} : Set P) := by
  have h := (GeometricallyConnected.iff_geometricallyConnected_fiber f).1 inferInstance w
  haveI : ConnectedSpace (f.fiber w) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f.fiberToSpecResidueField w)
  haveI : ConnectedSpace (f ⁻¹' {w} : Set P) :=
    Function.Surjective.connectedSpace (f.fiberHomeo w).surjective (f.fiberHomeo w).continuous
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

attribute [local instance] Hom.group

theorem comap_vanishingIdeal_aux {S : Scheme.{u}} (G X : Over S) [GrpObj G]
    [Smooth G.hom] [GeometricallyConnected G.hom] [ModObj G X] {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    (Z : TopologicalSpace.Closeds X.left) (hZK : (Z : Set X.left) ⊆ K.support)
    (hZ : IsOpen ((↑) ⁻¹' (Z : Set X.left) : Set K.support)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap (ModObj.smul (M := G) (X := X)).left =
      (Scheme.IdealSheafData.vanishingIdeal Z).comap (snd G X).left := by
  have hsnd : Smooth (snd G X).left := by
    change Smooth (Limits.pullback.snd G.hom X.hom)
    infer_instance
  have hgc : GeometricallyConnected (snd G X).left := by
    change GeometricallyConnected (Limits.pullback.snd G.hom X.hom)
    infer_instance
  have key3 : ∀ {Y Z : Over S} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  -- the involution `(t, w) ↦ (t⁻¹, t w)`
  let φ : G ⊗ X ⟶ G ⊗ X := lift ((fst G X)⁻¹) (ModObj.smul (M := G) (X := X))
  have hφfst : φ ≫ fst G X = (fst G X)⁻¹ := lift_fst _ _
  have hφsnd : φ ≫ snd G X = ModObj.smul (M := G) (X := X) := lift_snd _ _
  have hφsmul : φ ≫ ModObj.smul (M := G) (X := X) = snd G X := by
    rw [hs, key3, hφfst, hφsnd, hs]
    exact inv_smul_smul _ _
  have hφφ : φ ≫ φ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hφfst, GrpObj.comp_inv, hφfst, inv_inv]
      simp
    · rw [Category.assoc, hφsnd, hφsmul]
      simp
  have hφiso : IsIso φ.left := by
    refine ⟨φ.left, ?_, ?_⟩ <;>
    · rw [← Over.comp_left, hφφ]
      rfl
  -- smoothness of the action
  have hact_eq : (ModObj.smul (M := G) (X := X)).left = φ.left ≫ (snd G X).left := by
    rw [← Over.comp_left, hφsnd]
  have hsmul : Smooth (ModObj.smul (M := G) (X := X)).left := by
    rw [hact_eq]
    infer_instance
  -- the unit section `w ↦ (1, w)`
  let e : X ⟶ G ⊗ X := lift (1 : X ⟶ G) (𝟙 X)
  have hesnd : e ≫ snd G X = 𝟙 X := lift_snd _ _
  have hesmul : e ≫ ModObj.smul (M := G) (X := X) = 𝟙 X := by
    have h : e ≫ ModObj.smul (M := G) (X := X) = (1 : X ⟶ G) • 𝟙 X := by
      rw [Hom.smul_def]
    rw [h, one_smul]
  have hep : e.left ≫ (snd G X).left = 𝟙 _ := by
    rw [← Over.comp_left, hesnd]
    rfl
  have heact : e.left ≫ (ModObj.smul (M := G) (X := X)).left = 𝟙 _ := by
    rw [← Over.comp_left, hesmul]
    rfl
  have hφpr : φ.left ≫ (snd G X).left = (ModObj.smul (M := G) (X := X)).left := hact_eq.symm
  have hφact : φ.left ≫ (ModObj.smul (M := G) (X := X)).left = (snd G X).left := by
    rw [← Over.comp_left, hφsmul]
  have hV : (ModObj.smul (M := G) (X := X)).left ⁻¹' (K.support : Set X.left) =
      (snd G X).left ⁻¹' (K.support : Set X.left) := by
    have h1 := congrArg (fun I : (G ⊗ X).left.IdealSheafData => (I.support : Set (G ⊗ X).left)) hK
    have h2 : ∀ f : (G ⊗ X).left ⟶ X.left,
        ((K.comap f).support : Set (G ⊗ X).left) = f ⁻¹' (K.support : Set X.left) := by
      intro f
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    rw [← h2, ← h2]
    exact h1
  have hfwd : (snd G X).left ⁻¹' (Z : Set X.left) ⊆
      (ModObj.smul (M := G) (X := X)).left ⁻¹' (Z : Set X.left) := by
    refine preimage_subset_of_fibres (ModObj.smul (M := G) (X := X)).left (snd G X).left
      (ModObj.smul (M := G) (X := X)).left.continuous (K.support : Set X.left) Z Z.isClosed hZK
      hZ hV (fun w _ => isPreconnected_fibre _ w) (fun w _ => ⟨e.left w, ?_, ?_⟩)
    · exact congrArg (fun f => f w) (congrArg (fun f : X.left ⟶ X.left => (f : X.left → X.left))
        hep)
    · exact congrArg (fun f => f w) (congrArg (fun f : X.left ⟶ X.left => (f : X.left → X.left))
        heact)
  have hbwd : (ModObj.smul (M := G) (X := X)).left ⁻¹' (Z : Set X.left) ⊆
      (snd G X).left ⁻¹' (Z : Set X.left) := by
    intro y hy
    have h1 : (snd G X).left (φ.left y) ∈ (Z : Set X.left) := by
      rw [← Scheme.Hom.comp_apply, hφpr]
      exact hy
    have h2 := hfwd h1
    simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, hφact] using h2
  have hEq : (ModObj.smul (M := G) (X := X)).left ⁻¹' (Z : Set X.left) =
      (snd G X).left ⁻¹' (Z : Set X.left) := Set.Subset.antisymm hbwd hfwd
  let T' : TopologicalSpace.Closeds (G ⊗ X).left :=
    ⟨(snd G X).left ⁻¹' (Z : Set X.left), Z.isClosed.preimage (snd G X).left.continuous⟩
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth
      (ModObj.smul (M := G) (X := X)).left Z T' hEq.symm,
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth
      (snd G X).left Z T' rfl]

end Aux

end Helpers_lem_tzn1_al_local_desingularization_stable_component
