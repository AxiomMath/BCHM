module

public import Mathlib

/-!
# Composites of partial maps and partial isomorphisms of schemes

Let `f : X ⇀ Y` and `g : Y ⇀ Z` be partial maps of schemes, with `X` irreducible, `Y` nonempty
and `f` dominant, so that the composite `f.comp g : X ⇀ Z` (Mathlib's `g ∘ f`) is defined on the
points of the domain of `f` sent into the domain of `g`. This file records how such composites
are evaluated at points and how they represent composites of rational maps:

* two partial maps to a separated scheme representing the same rational map agree at every point
  where both are defined;
* `g ∘ f` is computed pointwise, `(g ∘ f)(x) = g (f x)`;
* if `f` lifts through the domain of `g` on a dense open `O`, the composite rational map is
  represented by the composite of the lift with `g` on `O`;
* the rational map of the composite `e₁.trans e₂` of partial isomorphisms is the composite of
  their rational maps.

It also records that a scheme with a separated morphism to a separated scheme is separated.

## Main results

* `AlgebraicGeometry.Scheme.PartialMap.equiv.hom_apply_eq`: equivalent partial maps to a
  separated scheme agree on the intersection of their domains.
* `AlgebraicGeometry.Scheme.PartialMap.exists_comp_hom_apply`: the composite of partial maps is
  computed pointwise.
* `AlgebraicGeometry.Scheme.PartialMap.toRationalMap_comp_eq_of_lift`: the composite of the
  rational maps of `f` and `g` is represented by a lift of `f` through the domain of `g`.
* `AlgebraicGeometry.Scheme.PartialIso.isDominant_toPartialMap_hom`: a partial isomorphism is
  dominant.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_trans`: the rational map of `e₁.trans e₂`
  is the composite of those of `e₁` and `e₂`.
* `AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated_hom`: a scheme with a separated morphism
  to a separated scheme is separated.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- Two partial maps to a separated scheme representing the same rational map agree at every
point of the intersection of their domains: the locus where they agree is closed in that
intersection (it is the equalizer, a closed subscheme) and contains a dense open. -/
theorem Scheme.PartialMap.equiv.hom_apply_eq [Z.IsSeparated] {g g' : X.PartialMap Z}
    (h : g.equiv g') {x : X} (hx : x ∈ g.domain) (hx' : x ∈ g'.domain) :
    g.hom ⟨x, hx⟩ = g'.hom ⟨x, hx'⟩ := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := h
  let D : X.Opens := g.domain ⊓ g'.domain
  have hWD : W ≤ D := le_inf hWl hWr
  let a : D.toScheme ⟶ Z := X.homOfLE (inf_le_left : D ≤ g.domain) ≫ g.hom
  let b : D.toScheme ⟶ Z := X.homOfLE (inf_le_right : D ≤ g'.domain) ≫ g'.hom
  have hk : X.homOfLE hWD ≫ a = X.homOfLE hWD ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    rwa [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
  let l := Limits.equalizer.lift (f := a) (g := b) (X.homOfLE hWD) hk
  have hl : l ≫ Limits.equalizer.ι a b = X.homOfLE hWD := Limits.equalizer.lift_ι _ _
  have hclosed : IsClosed (Set.range (Limits.equalizer.ι a b)) :=
    (Scheme.Hom.isClosedEmbedding (Limits.equalizer.ι a b)).isClosed_range
  have hall : ∀ p : D.toScheme, p ∈ Set.range (Limits.equalizer.ι a b) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hopen : IsOpen (D.ι '' (Set.range (Limits.equalizer.ι a b))ᶜ) :=
      D.ι.isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
    obtain ⟨y, ⟨q, hq, hqy⟩, hyW⟩ := hW.inter_open_nonempty _ hopen ⟨D.ι p, p, hp, rfl⟩
    refine hq ?_
    let w : W.toScheme := ⟨y, hyW⟩
    have hqe : q = X.homOfLE hWD w := by
      apply D.ι.isOpenEmbedding.injective
      rw [hqy]
      exact (Scheme.homOfLE_apply hWD w).symm
    rw [hqe, ← hl]
    exact ⟨l w, rfl⟩
  obtain ⟨e, he⟩ := hall ⟨x, hx, hx'⟩
  have := congrArg (fun φ => φ e) (Limits.equalizer.condition a b)
  simp only [Scheme.Hom.comp_apply] at this
  rw [he] at this
  have e1 : X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩ = ⟨x, hx⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have e2 : X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩ = ⟨x, hx'⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  change g.hom (X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩) =
    g'.hom (X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩) at this
  rwa [e1, e2] at this

/-- The composite `g ∘ f` of partial maps is defined at every point `x` of the domain of `f`
which `f` sends into the domain of `g`, and there `(g ∘ f)(x) = g (f x)`. -/
theorem Scheme.PartialMap.exists_comp_hom_apply [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) (x : X) (hx : x ∈ f.domain)
    (hy : f.hom ⟨x, hx⟩ ∈ g.domain) :
    ∃ h : x ∈ (f.comp g).domain, (f.comp g).hom ⟨x, h⟩ = g.hom ⟨f.hom ⟨x, hx⟩, hy⟩ := by
  have h : x ∈ (f.comp g).domain := ⟨⟨x, hx⟩, hy, rfl⟩
  refine ⟨h, ?_⟩
  set w := (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ⟨x, h⟩
  have e0 : f.domain.ι ((f.hom ⁻¹ᵁ g.domain).ι w) = x := by
    have := congrArg (fun φ => φ ⟨x, h⟩)
      (Scheme.Hom.isoImage_inv_ι f.domain.ι (f.hom ⁻¹ᵁ g.domain))
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have e1 : (f.hom ⁻¹ᵁ g.domain).ι w = ⟨x, hx⟩ := Subtype.ext e0
  have e2 : g.domain.ι ((f.hom ∣_ g.domain) w) = f.hom ((f.hom ⁻¹ᵁ g.domain).ι w) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun φ => φ w) (morphismRestrict_ι f.hom g.domain)
  rw [e1] at e2
  have e3 : (f.hom ∣_ g.domain) w = ⟨f.hom ⟨x, hx⟩, hy⟩ := Subtype.ext e2
  show g.hom ((f.hom ∣_ g.domain) w) = _
  rw [e3]

/-- Let `f : X ⇀ Y` be dominant and `g : Y ⇀ Z`. If on a dense open `O` of the domain of `f` the
map `f` lifts through the domain of `g` as `β`, then `g ∘ f` is represented, as a rational map,
by `β ≫ g` on `O`. -/
theorem Scheme.PartialMap.toRationalMap_comp_eq_of_lift [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl

/-- The partial map underlying a partial isomorphism is dominant: it is an isomorphism onto a
dense open. -/
theorem Scheme.PartialIso.isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

private theorem Scheme.Opens.isoOfLE_inv_ι_eq_homOfLE {U V : X.Opens} (h : U ≤ V) :
    (Scheme.Opens.isoOfLE h).inv ≫ (V.ι ⁻¹ᵁ U).ι = X.homOfLE h := by
  rw [← cancel_mono V.ι]; simp

private theorem Scheme.PartialIso.restrictSource_iso_hom_ι (e : X.PartialIso Y) (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').iso.hom ≫ (e.restrictSource U hU hU').target.ι =
      X.homOfLE hU' ≫ e.iso.hom ≫ e.target.ι := by
  simp [Scheme.PartialIso.restrictSource, reassoc_of% Scheme.Opens.isoOfLE_inv_ι_eq_homOfLE]

private theorem Scheme.PartialIso.restrictSource_target_le (e : X.PartialIso Y) (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').target ≤ e.target := by
  change e.target.ι ''ᵁ _ ≤ e.target
  exact (Scheme.Hom.image_le_opensRange _ _).trans (by simp)

private theorem Scheme.PartialIso.restrictSource_iso_hom_homOfLE (e : X.PartialIso Y)
    (U : X.Opens) (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').iso.hom ≫ Y.homOfLE (e.restrictSource_target_le U hU hU') =
      X.homOfLE hU' ≫ e.iso.hom := by
  refine (cancel_mono e.target.ι).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ (Scheme.homOfLE_ι _ _)).trans
    ((e.restrictSource_iso_hom_ι U hU hU').trans (Category.assoc _ _ _).symm))

private theorem Scheme.PartialIso.restrictTarget_source_le (e : X.PartialIso Y) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) :
    (e.restrictTarget V hV hV').source ≤ e.source :=
  e.symm.restrictSource_target_le V hV hV'

private theorem Scheme.PartialIso.restrictTarget_iso_hom_ι (e : X.PartialIso Y) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) :
    (e.restrictTarget V hV hV').iso.hom ≫ V.ι =
      X.homOfLE (e.restrictTarget_source_le V hV hV') ≫ e.iso.hom ≫ e.target.ι := by
  have h2 := e.symm.restrictSource_iso_hom_homOfLE V hV hV'
  change (e.symm.restrictSource V hV hV').iso.inv ≫ V.ι = _
  refine (Iso.inv_comp_eq _).2 ?_
  refine Eq.trans ?_ ((reassoc_of% h2) (e.iso.hom ≫ e.target.ι)).symm
  exact (by simp : V.ι = Y.homOfLE hV' ≫ e.iso.inv ≫ e.iso.hom ≫ e.target.ι)

/-- If `F` and `G` restrict the partial isomorphisms `f` and `g` and the target of `F` is the
source of `G`, then `F.trans' G` represents the composite of the rational maps of `f` and `g`. -/
private theorem Scheme.PartialIso.toRationalMap_trans'_eq [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialIso Y) (g : Y.PartialIso Z) (F : X.PartialIso Y) (G : Y.PartialIso Z)
    (e : F.target = G.source) (hFs : F.source ≤ f.source) (hGs : G.source ≤ g.source)
    (hF : F.iso.hom ≫ F.target.ι = X.homOfLE hFs ≫ f.iso.hom ≫ f.target.ι)
    (hG : G.iso.hom ≫ G.target.ι = Y.homOfLE hGs ≫ g.iso.hom ≫ g.target.ι) :
    haveI := f.isDominant_toPartialMap_hom
    (F.trans' G e).toRationalMap = f.toRationalMap.comp g.toRationalMap := by
  haveI := f.isDominant_toPartialMap_hom
  have hFs' : F.source ≤ f.toPartialMap.domain := hFs
  have hGs' : G.source ≤ g.toPartialMap.domain := hGs
  rw [Scheme.PartialMap.toRationalMap_comp_eq_of_lift f.toPartialMap g.toPartialMap
    (O := F.source) F.dense_source hFs' (F.iso.hom ≫ (Y.isoOfEq e).hom ≫ Y.homOfLE hGs') (by
      rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι]
      exact hF)]
  change (F.trans' G e).toPartialMap.toRationalMap = _
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  change (F.iso.hom ≫ (Y.isoOfEq e).hom ≫ G.iso.hom) ≫ G.target.ι =
    (X.isoOfEq rfl).hom ≫ ((F.iso.hom ≫ (Y.isoOfEq e).hom ≫ Y.homOfLE hGs') ≫
      g.iso.hom ≫ g.target.ι)
  simp [hG]
  rfl

/-- The rational map of the composite `f.trans g` of partial isomorphisms is the composite of
the rational maps of `f` and `g`. -/
theorem Scheme.PartialIso.toRationalMap_trans [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialIso Y) (g : Y.PartialIso Z) [f.toRationalMap.IsDominant] :
    (f.trans g).toRationalMap = f.toRationalMap.comp g.toRationalMap := by
  have hV := f.dense_target.inter_of_isOpen_right g.dense_source g.source.2
  exact f.toRationalMap_trans'_eq g _ _ rfl (f.restrictTarget_source_le _ hV inf_le_left)
    inf_le_right (f.restrictTarget_iso_hom_ι _ hV inf_le_left)
    (g.restrictSource_iso_hom_ι _ hV inf_le_right)

/-- A scheme with a separated morphism to a separated scheme is separated. -/
theorem Scheme.IsSeparated.of_isSeparated_hom (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] :
    X.IsSeparated :=
  ⟨by rw [Limits.terminal.hom_ext (Limits.terminal.from X) (f ≫ Limits.terminal.from Y)]
      infer_instance⟩

end AlgebraicGeometry
