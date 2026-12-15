module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ActionFromAutomorphismsAux

/-!
Helpers of card `lem_tzn1_qt_slice_pullback_eigen`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_pullback_eigen` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_pullback_eigen

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Limits Opposite
open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms




section Aux


/-- Sections over an open `U` of a scheme `K` covered by open immersions `f i : X ⟶ K` are
determined by their restrictions along the `f i`. -/
lemma eq_of_forall_appLE {K X : Scheme.{u}} {ι : Type u} (f : ι → (X ⟶ K))
    [∀ i, IsOpenImmersion (f i)] (hsurj : ∀ z : K, ∃ i y, f i y = z) (U : K.Opens)
    (W : X.Opens) (hle : ∀ i, W ≤ f i ⁻¹ᵁ U) (hge : ∀ i, f i ⁻¹ᵁ U ≤ W)
    (s t : Γ(K, U)) (h : ∀ i, (f i).appLE U W (hle i) s = (f i).appLE U W (hle i) t) :
    s = t := by
  refine TopCat.Presheaf.section_ext K.sheaf U s t fun x hx => ?_
  obtain ⟨i, y, rfl⟩ := hsurj x
  have hy : y ∈ (f i) ⁻¹ᵁ U := hx
  have h1 := Scheme.Hom.germ_stalkMap (f i) U y hx
  have h2 : (K.presheaf.germ U (f i y) hx ≫ (f i).stalkMap y) s =
      (K.presheaf.germ U (f i y) hx ≫ (f i).stalkMap y) t := by
    rw [h1]
    simp only [CommRingCat.comp_apply]
    have h3 := congrArg (X.presheaf.germ W y (hge i hy)) (h i)
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply] at h3
    simp only [TopCat.Presheaf.germ_res_apply] at h3
    exact h3
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback (f := (f i).stalkMap y)) h2

lemma appLE_id_apply {X : Scheme.{u}} (g : X ⟶ X) (hg : g = 𝟙 X) (W : X.Opens)
    (h : W ≤ g ⁻¹ᵁ W) (a : Γ(X, W)) : g.appLE W W h a = a := by
  subst hg
  simp only [Scheme.Hom.appLE]
  have : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id _
  rw [this]
  rfl

lemma appLE_comp_apply {K X : Scheme.{u}} (act : K ⟶ X) (e : X ⟶ K) (W : X.Opens)
    (O : K.Opens) (a : Γ(X, W)) (h : O ≤ act ⁻¹ᵁ W) (hle : W ≤ e ⁻¹ᵁ O)
    (h' : W ≤ (e ≫ act) ⁻¹ᵁ W) :
    (e).appLE O W hle ((act.app W ≫ K.presheaf.map (homOfLE h).op) a) =
      ((e ≫ act).app W ≫ X.presheaf.map (homOfLE h').op) a := by
  have := Scheme.Hom.appLE_comp_appLE e act W O W h hle
  exact ConcreteCategory.congr_hom this a

lemma appLE_const_apply {K X T : Scheme.{u}} (e : X ⟶ K) (fst : K ⟶ T) (χ : Γ(T, ⊤))
    (W : X.Opens) (O : K.Opens) (hle : W ≤ e ⁻¹ᵁ O) :
    e.appLE O W hle (K.presheaf.map (homOfLE (le_top (a := O))).op (fst.appTop χ)) =
      X.presheaf.map (homOfLE le_top).op ((e ≫ fst).appTop χ) := by
  have h1 := Scheme.Hom.map_appLE e (U := O) (U' := ⊤) (V := W) hle (homOfLE (le_top (a := O))).op
  have h2 := ConcreteCategory.congr_hom h1 (fst.appTop χ)
  simp only [CommRingCat.comp_apply] at h2
  rw [h2]
  rfl

/-- The scheme-theoretic form of the eigenvector criterion: if `K` is covered by open immersions
`e i : X ⟶ K` that are sections of `pr`, then an equation of sections over
`act⁻¹ W ⊓ pr⁻¹ W` holds iff it holds after pullback along every `e i`. -/
lemma eq_iff_forall_appLE {K X T : Scheme.{u}} {ι : Type u} (e : ι → (X ⟶ K))
    [∀ i, IsOpenImmersion (e i)] (hsurj : ∀ z : K, ∃ i y, e i y = z)
    (act pr : K ⟶ X) (fst : K ⟶ T) (χ : Γ(T, ⊤)) (W : X.Opens)
    (hpr : ∀ i, e i ≫ pr = 𝟙 X) (hW : ∀ i, (e i ≫ act) ⁻¹ᵁ W = W) (a : Γ(X, W)) :
    (act.app W ≫ K.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ W))).op) a =
      K.presheaf.map (homOfLE (le_top (a := act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W))).op (fst.appTop χ) *
        (pr.app W ≫ K.presheaf.map (homOfLE (inf_le_right (a := act ⁻¹ᵁ W))).op) a ↔
    ∀ i, ((e i ≫ act).app W ≫ X.presheaf.map (homOfLE (hW i).ge).op) a =
      X.presheaf.map (homOfLE le_top).op ((e i ≫ fst).appTop χ) * a := by
  have hpt : ∀ i (x : X), pr (e i x) = x := fun i x => by
    have := congrArg (fun g => g x) (hpr i)
    exact this
  have hle : ∀ i, W ≤ e i ⁻¹ᵁ (act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) := fun i x hx => by
    refine ⟨?_, ?_⟩
    · have : x ∈ (e i ≫ act) ⁻¹ᵁ W := by rw [hW i]; exact hx
      exact this
    · show pr (e i x) ∈ W
      rw [hpt]; exact hx
  have hge : ∀ i, e i ⁻¹ᵁ (act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ≤ W := fun i x hx => by
    have : pr (e i x) ∈ W := hx.2
    rwa [hpt] at this
  have hL : ∀ i, (e i).appLE _ W (hle i)
      ((act.app W ≫ K.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ W))).op) a) =
        ((e i ≫ act).app W ≫ X.presheaf.map (homOfLE (hW i).ge).op) a :=
    fun i => appLE_comp_apply act (e i) W _ a inf_le_left (hle i) (hW i).ge
  have hR : ∀ i, (e i).appLE _ W (hle i)
      ((pr.app W ≫ K.presheaf.map (homOfLE (inf_le_right (a := act ⁻¹ᵁ W))).op) a) = a :=
    fun i => by
    rw [appLE_comp_apply pr (e i) W _ a inf_le_right (hle i) (by rw [hpr i]; exact le_rfl)]
    exact appLE_id_apply (e i ≫ pr) (hpr i) W (by rw [hpr i]; exact le_rfl) a
  constructor
  · intro E i
    have := congrArg ((e i).appLE _ W (hle i)) E
    rw [hL, map_mul, appLE_const_apply, hR] at this
    exact this
  · intro H
    refine eq_of_forall_appLE e hsurj _ W hle hge _ _ fun i => ?_
    rw [hL, map_mul, appLE_const_apply, hR]
    exact H i

/-- A cofan of schemes which is a colimit consists of open immersions covering the vertex. -/
lemma isOpenImmersion_of_isColimit {K : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ K) (hc : IsColimit (Cofan.mk K f)) :
    (∀ i, IsOpenImmersion (f i)) ∧ ∀ z : K, ∃ i y, f i y = z := by
  let e : (∐ Y : Scheme.{u}) ≅ K :=
    (colimit.isColimit (Discrete.functor Y)).coconePointUniqueUpToIso hc
  have hf : ∀ i, f i = Sigma.ι Y i ≫ e.hom := fun i => by
    have := (colimit.isColimit (Discrete.functor Y)).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    exact this.symm
  have cov : ∀ w : (∐ Y : Scheme.{u}), ∃ (i : ι) (y : Y i), Sigma.ι Y i y = w := fun w => by
    obtain ⟨y, hy⟩ := (sigmaOpenCover Y).covers w
    exact ⟨_, y, hy⟩
  refine ⟨fun i => ?_, fun z => ?_⟩
  · rw [hf]; infer_instance
  · obtain ⟨i, y', hy'⟩ := cov (e.inv z)
    refine ⟨i, y', ?_⟩
    have h3 : ∀ i (y : Y i), f i y = e.hom (Sigma.ι Y i y) := fun i y => by
      rw [hf i]; rfl
    rw [h3, hy']
    exact congrArg (fun g => g z) (e.inv_hom_id)

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]





end Aux

end Helpers_lem_tzn1_qt_slice_pullback_eigen
