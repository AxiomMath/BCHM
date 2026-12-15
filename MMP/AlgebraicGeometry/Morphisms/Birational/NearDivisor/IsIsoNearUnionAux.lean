module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bsl_iso_near_union`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_iso_near_union` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_iso_near_union

universe u v

open CategoryTheory AlgebraicGeometry
open TopologicalSpace




section Helpers


/-- The canonical representative of a rational map restricts to any other representative. -/
lemma restrict_eq {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated] (φ : X.RationalMap Y)
    (g : X.PartialMap Y) (hg : g.toRationalMap = φ) :
    ∃ h : g.domain ≤ φ.toPartialMap.domain,
      X.homOfLE h ≫ φ.toPartialMap.hom = g.hom := by
  subst hg
  exact ⟨g.le_domain_toRationalMap, Scheme.PartialMap.toPartialMap_toRationalMap_restrict g⟩

/-- Two local inverses of open immersions into an integral separated scheme `X` agree on overlaps. -/
lemma inj_aux {X Y : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    {A B : Scheme.{u}} (pA : A ⟶ X) (pB : B ⟶ X) [IsOpenImmersion pA] [IsOpenImmersion pB]
    {A' B' : Y.Opens} (ιA : A ≅ A'.toScheme) (ιB : B ≅ B'.toScheme)
    (H : ∀ (C : Scheme.{u}) (c₁ : C ⟶ A) (c₂ : C ⟶ B), c₁ ≫ pA = c₂ ≫ pB →
      c₁ ≫ ιA.hom ≫ A'.ι = c₂ ≫ ιB.hom ≫ B'.ι)
    (a : A) (b : B) (hab : (ιA.hom ≫ A'.ι) a = (ιB.hom ≫ B'.ι) b) : pA a = pB b := by
  haveI : IsReduced A := isReduced_of_isOpenImmersion pA
  set fA := ιA.hom ≫ A'.ι with hfA
  let T : A.Opens := fA ⁻¹ᵁ B'
  let e : T.toScheme ⟶ X := T.ι ≫ pA
  haveI : IsOpenImmersion e := inferInstance
  haveI : IsReduced T.toScheme := inferInstance
  let W : Scheme.Opens T.toScheme := e ⁻¹ᵁ pB.opensRange
  let k : W.toScheme ⟶ B := IsOpenImmersion.lift pB (W.ι ≫ e) (by
    rintro _ ⟨w, rfl⟩
    exact w.2)
  have hk : k ≫ pB = W.ι ≫ e := IsOpenImmersion.lift_fac _ _ _
  let bm : T.toScheme ⟶ X := (fA ∣_ B') ≫ ιB.inv ≫ pB
  have hdense : IsDominant W.ι := by
    refine ⟨?_⟩
    have h1 : Dense (Set.range pB) := (pB.isOpenEmbedding.isOpen_range).dense ⟨pB b, b, rfl⟩
    have h2 : Dense (e ⁻¹' Set.range pB) := h1.preimage e.isOpenEmbedding.isOpenMap
    rw [DenseRange, Scheme.Opens.range_ι]
    exact h2
  have h1 : W.ι ≫ e = W.ι ≫ bm := by
    have hH := H W (W.ι ≫ T.ι) k (by simp [e, ← hk])
    have h3 : W.ι ≫ (fA ∣_ B') = k ≫ ιB.hom := by
      rw [← cancel_mono B'.ι]
      simpa [Category.assoc] using hH
    have : W.ι ≫ bm = k ≫ pB := by
      simp only [bm]
      rw [← Category.assoc, ← Category.assoc, h3]
      simp
    rw [this, hk]
  have h2 : e = bm := ext_of_isDominant W.ι h1
  have hmem : a ∈ T := by
    show fA a ∈ B'
    rw [hab]; exact (ιB.hom b).2
  let t : T.toScheme := ⟨a, hmem⟩
  have h4 : e t = bm t := by rw [h2]
  have h5 : (fA ∣_ B') t = ιB.hom b := by
    apply B'.ι.isOpenEmbedding.injective
    have : ((fA ∣_ B') ≫ B'.ι) t = (T.ι ≫ fA) t := by rw [morphismRestrict_ι]
    exact this.trans hab
  have h6 : bm t = pB b := by
    show pB (ιB.inv ((fA ∣_ B') t)) = _
    rw [h5]
    simp
  exact h4.trans h6

/-- An injective morphism which is locally an open immersion is an open immersion. -/
lemma isOpenImmersion_of_injective_of_local {O Y : Scheme.{u}} (F : O ⟶ Y) {ι : Type v}
    {A : ι → Scheme.{u}} (p : ∀ i, A i ⟶ O) [∀ i, IsOpenImmersion (p i)]
    (hcov : ∀ x : O, ∃ i, ∃ a : A i, p i a = x)
    (hloc : ∀ i, IsOpenImmersion (p i ≫ F))
    (hinj : Function.Injective F) : IsOpenImmersion F := by
  have hopen : IsOpenMap F := by
    intro V hV
    have : F '' V = ⋃ i, (p i ≫ F) '' (p i ⁻¹' V) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Scheme.Hom.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, a, rfl⟩ := hcov x
        exact ⟨i, a, hx, rfl⟩
      · rintro ⟨i, x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [this]
    exact isOpen_iUnion fun i =>
      (hloc i).base_open.isOpenMap _ ((p i).continuous.isOpen_preimage _ hV)
  have hemb : Topology.IsOpenEmbedding F :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap F.continuous hinj hopen
  haveI : ∀ x, IsIso (F.stalkMap x) := by
    intro x
    obtain ⟨i, a, rfl⟩ := hcov x
    have h1 : IsIso ((p i ≫ F).stalkMap a) := inferInstance
    have h2 := Scheme.Hom.stalkMap_comp (p i) F a
    have h3 : IsIso (F.stalkMap (p i a) ≫ (p i).stalkMap a) := by
      rw [← h2]; exact h1
    have h4 : IsIso ((p i).stalkMap a) := inferInstance
    exact IsIso.of_isIso_comp_right (F.stalkMap (p i a)) ((p i).stalkMap a)
  exact IsOpenImmersion.of_isIso_stalkMap F hemb

end Helpers

end Helpers_lem_bsl_iso_near_union
