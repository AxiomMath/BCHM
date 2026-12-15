module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder

/-!
# Isomorphisms near a union of subsets

Let `φ : X ⤏ Y` be a rational map from an integral separated scheme to a separated scheme, and
`Z i ⊆ X` a family of subsets such that `φ` is an isomorphism near each `Z i`. Then `φ` is an
isomorphism near `⋃ i, Z i`.

Indeed, let `ι i : O i ≅ O' i` be the local isomorphisms. Two representatives of `φ` agree on a
dense open subset of `X`, so, `X` being reduced and `Y` separated, the restrictions of `φ` to
`O i` glue to a morphism `⋃ O i → ⋃ O' i`. Likewise the inverses `(ι i)⁻¹` agree on a dense open
subset of each nonempty `O' i ∩ O' j` (which is irreducible, being open in `O' i ≅ O i`), hence
on all of it as `X` is separated, and glue to an inverse.

## Main results

* `RationalMap.IsIsoNear.iUnion`: a rational map that is an isomorphism near every member of a
  family of subsets is an isomorphism near their union.

## Implementation notes

[BCHM] states this for finitely many subsets `Z₁, …, Z_r` with `r ≥ 1` and a birational map of
normal varieties. The statement here allows an arbitrary family (for the empty family the
conclusion is trivial), and asks only that `X` be integral and `X`, `Y` separated. Birationality of
`φ` is not a hypothesis: it follows from `φ` being an isomorphism near a nonempty subset, and the
conclusion is trivial otherwise. Normality is not used. Irreducibility of `X` cannot be dropped
(the fold map `Spec k ⊔ Spec k → Spec k` is an isomorphism near each point but not near both), nor
can separatedness of `X` (the line with doubled origin mapping to the affine line).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.Mori.RationalMap

section Helpers

open TopologicalSpace

/-- The canonical representative of a rational map restricts to any other representative. -/
private lemma restrict_eq {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated] (φ : X.RationalMap Y)
    (g : X.PartialMap Y) (hg : g.toRationalMap = φ) :
    ∃ h : g.domain ≤ φ.toPartialMap.domain,
      X.homOfLE h ≫ φ.toPartialMap.hom = g.hom := by
  subst hg
  exact ⟨g.le_domain_toRationalMap, Scheme.PartialMap.toPartialMap_toRationalMap_restrict g⟩

/-- Two local inverses of open immersions into an integral separated scheme `X` agree on
overlaps. -/
private lemma inj_aux {X Y : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    {A B : Scheme.{u}} (pA : A ⟶ X) (pB : B ⟶ X) [IsOpenImmersion pA] [IsOpenImmersion pB]
    {A' B' : Y.Opens} (ιA : A ≅ A'.toScheme) (ιB : B ≅ B'.toScheme)
    (H : ∀ (C : Scheme.{u}) (c₁ : C ⟶ A) (c₂ : C ⟶ B), c₁ ≫ pA = c₂ ≫ pB →
      c₁ ≫ ιA.hom ≫ A'.ι = c₂ ≫ ιB.hom ≫ B'.ι)
    (a : A) (b : B) (hab : (ιA.hom ≫ A'.ι) a = (ιB.hom ≫ B'.ι) b) : pA a = pB b := by
  haveI : IsReduced A := isReduced_of_isOpenImmersion pA
  set fA := ιA.hom ≫ A'.ι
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
    rw [hab]
    exact (ιB.hom b).2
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
private lemma isOpenImmersion_of_injective_of_local {O Y : Scheme.{u}} (F : O ⟶ Y) {ι : Type v}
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
    exact IsIso.of_isIso_comp_right (F.stalkMap (p i a)) ((p i).stalkMap a)
  exact IsOpenImmersion.of_isIso_stalkMap F hemb

end Helpers

/-- **Isomorphisms near a union.** Let `φ : X ⤏ Y` be a rational map from an integral separated
scheme to a separated scheme. If `φ` is an isomorphism near each member `Z i` of a family of
subsets of `X`, then `φ` is an isomorphism near `⋃ i, Z i`. -/
@[mmp "lem_bsl_iso_near_union"]
public theorem IsIsoNear.iUnion {X Y : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [Y.IsSeparated] {φ : RationalMap X Y} {ι : Type v} {Z : ι → Set X}
    (h : ∀ i, IsIsoNear φ (Z i)) : IsIsoNear φ (⋃ i, Z i) := by
  classical
  choose O O' hZ ι g hg hO hι using h
  set g0 : X.PartialMap Y := φ.toPartialMap
  have hg0φ : g0.toRationalMap = φ := Scheme.RationalMap.toRationalMap_toPartialMap φ
  have hkey : ∀ i, ∃ hD : O i ≤ g0.domain,
      X.homOfLE hD ≫ g0.hom = (ι i).hom ≫ (O' i).ι := by
    intro i
    obtain ⟨h1, h2⟩ := restrict_eq φ (g i) (hg i)
    refine ⟨(hO i).trans h1, ?_⟩
    rw [← Scheme.homOfLE_homOfLE X (hO i) h1, Category.assoc, h2]
    exact hι i
  choose hD hkey using hkey
  let Ou : X.Opens := ⨆ i, O i
  have hOD : Ou ≤ g0.domain := iSup_le hD
  have hle : ∀ i, O i ≤ Ou := fun i => le_iSup O i
  let f : Ou.toScheme ⟶ Y := X.homOfLE hOD ≫ g0.hom
  have hpf : ∀ i, X.homOfLE (hle i) ≫ f = (ι i).hom ≫ (O' i).ι := by
    intro i
    simp only [f, ← Category.assoc, Scheme.homOfLE_homOfLE]
    exact hkey i
  have hcov : ∀ x : Ou.toScheme, ∃ i, ∃ a : (O i).toScheme, X.homOfLE (hle i) a = x := by
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
    exact ⟨i, ⟨x.1, hi⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨i, a, rfl⟩ := hcov x
    obtain ⟨j, b, rfl⟩ := hcov y
    have hab : ((ι i).hom ≫ (O' i).ι) a = ((ι j).hom ≫ (O' j).ι) b := by
      rw [← hpf, ← hpf]; exact hxy
    have H : ∀ (C : Scheme.{u}) (c₁ : C ⟶ (O i).toScheme) (c₂ : C ⟶ (O j).toScheme),
        c₁ ≫ (O i).ι = c₂ ≫ (O j).ι → c₁ ≫ (ι i).hom ≫ (O' i).ι = c₂ ≫ (ι j).hom ≫ (O' j).ι := by
      intro C c₁ c₂ hc
      have : c₁ ≫ X.homOfLE (hD i) = c₂ ≫ X.homOfLE (hD j) := by
        rw [← cancel_mono g0.domain.ι]; simpa using hc
      rw [← hkey i, ← hkey j, ← Category.assoc, ← Category.assoc, this]
    have := inj_aux (O i).ι (O j).ι (ι i) (ι j) H a b hab
    apply Ou.ι.isOpenEmbedding.injective
    have e1 : ∀ k (c : (O k).toScheme), Ou.ι (X.homOfLE (hle k) c) = (O k).ι c := by
      intro k c
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rw [e1, e1]
    exact this
  haveI : IsOpenImmersion f :=
    isOpenImmersion_of_injective_of_local f (A := fun i => (O i).toScheme)
      (fun i => X.homOfLE (hle i)) hcov (fun i => by rw [hpf i]; infer_instance) hinj
  refine ⟨Ou, f.opensRange, ?_, f.isoOpensRange, g0, hg0φ, hOD, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hZ i hi⟩
  · exact (Scheme.Hom.isoOpensRange_hom_ι f).symm

end MMP.Mori.RationalMap
