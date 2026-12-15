module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne

/-!
# Composition of birational contractions

Let `π : X ⟶ U`, `πY : Y ⟶ U` and `πZ : Z ⟶ U` be projective morphisms, and let `ϕ : X ⤏ Y` and
`φ : Y ⤏ Z` be birational contractions over `U`. Then `φ ∘ ϕ : X ⤏ Z` is a birational contraction
over `U`. The composite is birational and a map over `U`; it is a morphism in codimension one
because `X` is normal and `Z` is projective over `U`; and a prime divisor `F` of `Z` is `φ_* G` for
a prime divisor `G` of `Y`, which is in turn `ϕ_* P` for a prime divisor `P` of `X`, so that
`F = (φ ∘ ϕ)_* P` is not `(φ ∘ ϕ)⁻¹`-exceptional.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.comp`: the composite of two birational
  contractions over `U` is a birational contraction over `U`.

## Implementation notes

The composite `φ ∘ ϕ` is Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp`, which is defined
for a dominant first factor with irreducible source and nonempty target. These conditions hold for
a birational `ϕ` from a variety `X`, and are taken as the instance arguments `[IsIntegral X]`,
`[Nonempty Y]` and `[ϕ.IsDominant]` so that the composite can be formed.

In [BCHM], `X`, `Y` and `Z` are normal quasi-projective varieties. The theorem
`BCHM.RationalMap.IsBirationalContractionOver.comp` only assumes that `X` is a normal variety,
which is what makes the composite a morphism in codimension one, and that `U` is separated, so that
`Z` is separated and the representatives of `φ ∘ ϕ` agree on the intersections of their domains.
Projectivity of `π`, `πY` and `πZ` is part of `BCHM.RationalMap.IsBirationalContractionOver`.

Neither `Y` nor `Z` is assumed reduced. Two representatives of a rational map to a separated
scheme then agree at every point of the intersection of their domains, because the equalizer of
the two morphisms is a closed subscheme containing a dense open subscheme; this suffices to
compute the transform of a prime divisor from any representative defined at its generic point.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Helpers

variable {X Y Z : Scheme.{u}}

/-- A projective morphism to a separated scheme has separated source. -/
private theorem isSeparated_of_isGrothendieckProjective {U : Scheme.{u}} [U.IsSeparated]
    {πY : Y ⟶ U} (h : IsGrothendieckProjective πY) : Y.IsSeparated := by
  haveI : IsProper πY := IsProjective.isProper h
  refine ⟨?_⟩
  have h1 : IsSeparated (πY ≫ Limits.terminal.from U) := inferInstance
  rwa [Limits.terminal.comp_from] at h1

/-- Two partial maps to a separated scheme representing the same rational map agree at every
point of the intersection of their domains. -/
private theorem apply_eq_of_equiv [Z.IsSeparated] {g g' : X.PartialMap Z}
    (h : g.equiv g') {x : X} (hx : x ∈ g.domain) (hx' : x ∈ g'.domain) :
    g.hom ⟨x, hx⟩ = g'.hom ⟨x, hx'⟩ := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := h
  let D : X.Opens := g.domain ⊓ g'.domain
  have hWD : W ≤ D := le_inf hWl hWr
  let a : D.toScheme ⟶ Z := X.homOfLE (inf_le_left : D ≤ g.domain) ≫ g.hom
  let b : D.toScheme ⟶ Z := X.homOfLE (inf_le_right : D ≤ g'.domain) ≫ g'.hom
  have hk : X.homOfLE hWD ≫ a = X.homOfLE hWD ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
    exact hWe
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
    have : q ∈ Set.range (Limits.equalizer.ι a b) := by
      have hqe : q = X.homOfLE hWD ⟨y, hyW⟩ :=
        D.ι.isOpenEmbedding.injective (hqy.trans (Scheme.homOfLE_apply hWD ⟨y, hyW⟩).symm)
      rw [hqe, ← hl]
      exact ⟨l ⟨y, hyW⟩, rfl⟩
    exact hq this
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

/-- If a representative `g'` of `φ` is defined at the generic point of a prime divisor `P`, the
transform of `P` under `φ` is the closure of the image of that generic point. -/
private theorem coe_transform_eq_closure_singleton' [Y.IsSeparated]
    {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hη : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
    change P.genericPoint ∈ P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  refine le_antisymm ?_ ?_
  · have : Mori.RationalMap.transform φ P.idealSheaf.support ≤
        ⟨closure {g'.hom ⟨P.genericPoint, hP⟩}, isClosed_closure⟩ := by
      refine Mori.RationalMap.transform_le_iff.mpr fun g hg => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : P.genericPoint ⤳ g.domain.ι q := by
        have : g.domain.ι q ∈ P.support := hq
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
        exact specializes_iff_mem_closure.mpr this
      have hηg : P.genericPoint ∈ g.domain := hq'.mem_open g.domain.isOpen q.2
      have h1 := (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
        (x := ⟨P.genericPoint, hηg⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
      have h2 := h1.map g.hom.continuous
      have h3 : g.hom ⟨P.genericPoint, hηg⟩ = g'.hom ⟨P.genericPoint, hP⟩ :=
        apply_eq_of_equiv (Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans hg'.symm)) hηg hP
      rw [h3] at h2
      exact specializes_iff_mem_closure.mp h2
    exact this
  · refine closure_minimal ?_ (Mori.RationalMap.transform φ P.idealSheaf.support).isClosed
    rw [Set.singleton_subset_iff]
    exact Mori.RationalMap.image_subset_transform g' hg' _ ⟨⟨P.genericPoint, hP⟩, hη, rfl⟩

/-- If the transform of a prime divisor `P` under `φ` is the prime divisor `E`, then the generic
point of `E` is the image of `η_P` under any representative of `φ` defined there. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some' [Y.IsSeparated]
    {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton' g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- If a representative `g'` of `φ` defined at `η_P` sends it to the generic point of the prime
divisor `E`, the transform of `P` under `φ` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq' [Y.IsSeparated]
    {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ)
    (hP : P.genericPoint ∈ g'.domain) (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [coe_transform_eq_closure_singleton' g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- The composite of partial maps is computed pointwise. -/
private theorem exists_comp_apply [PreirreducibleSpace X] [Nonempty Y] (f : X.PartialMap Y)
    [IsDominant f.hom] (g : Y.PartialMap Z) (x : X) (hx : x ∈ f.domain)
    (hy : f.hom ⟨x, hx⟩ ∈ g.domain) :
    ∃ h : x ∈ (f.comp g).domain, (f.comp g).hom ⟨x, h⟩ = g.hom ⟨f.hom ⟨x, hx⟩, hy⟩ := by
  have h : x ∈ (f.comp g).domain := ⟨⟨x, hx⟩, hy, rfl⟩
  refine ⟨h, ?_⟩
  set w := (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ⟨x, h⟩ with hw
  have e0 : f.domain.ι ((f.hom ⁻¹ᵁ g.domain).ι w) = x := by
    have := congrArg (fun φ => φ ⟨x, h⟩)
      (Scheme.Hom.isoImage_inv_ι f.domain.ι (f.hom ⁻¹ᵁ g.domain))
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have e1 : (f.hom ⁻¹ᵁ g.domain).ι w = ⟨x, hx⟩ := Subtype.ext e0
  have e2 : g.domain.ι ((f.hom ∣_ g.domain) w) = f.hom ((f.hom ⁻¹ᵁ g.domain).ι w) := by
    have := congrArg (fun φ => φ w) (morphismRestrict_ι f.hom g.domain)
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  rw [e1] at e2
  have e3 : (f.hom ∣_ g.domain) w = ⟨f.hom ⟨x, hx⟩, hy⟩ := Subtype.ext e2
  show g.hom ((f.hom ∣_ g.domain) w) = _
  rw [e3]

/-- The transform of a prime divisor under a composite of rational maps. -/
private theorem transformPrimeDivisor_comp_eq_some [IsIntegral X] [Nonempty Y]
    [Y.IsSeparated] [Z.IsSeparated]
    {ϕ : X.RationalMap Y} [ϕ.IsDominant] {φ : Y.RationalMap Z}
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y} {F : Mori.PrimeDivisor Z}
    (h₁ : Mori.RationalMap.transformPrimeDivisor ϕ P = some Q)
    (h₂ : Mori.RationalMap.transformPrimeDivisor φ Q = some F) :
    Mori.RationalMap.transformPrimeDivisor (ϕ.comp φ) P = some F := by
  obtain ⟨g₁, hP, hg₁⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₁).1
  obtain ⟨g₂, hQ, hg₂⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₂).1
  have hQeq := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₁ g₁ hg₁ hP
  have hFeq := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₂ g₂ hg₂ hQ
  subst hg₁ hg₂
  haveI : IsDominant g₁.hom :=
    (Scheme.RationalMap.isDominant_iff g₁.toRationalMap).mp inferInstance
  have hy : g₁.hom ⟨P.genericPoint, hP⟩ ∈ g₂.domain := by rw [← hQeq]; exact hQ
  obtain ⟨hd, hh⟩ := exists_comp_apply g₁ g₂ _ hP hy
  rw [Scheme.RationalMap.toRationalMap_comp]
  refine transformPrimeDivisor_eq_some_of_genericPoint_eq' (g' := g₁.comp g₂) rfl hd ?_
  rw [hh, hFeq]
  exact congrArg g₂.hom (Subtype.ext hQeq)

private theorem isoOfLE_inv_ι' {U V : X.Opens} (h : U ≤ V) :
    (Scheme.Opens.isoOfLE h).inv ≫ (V.ι ⁻¹ᵁ U).ι = X.homOfLE h := by
  rw [← cancel_mono V.ι]
  simp

private theorem restrictSource_iso_hom_ι (e : X.PartialIso Y) (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').iso.hom ≫ (e.restrictSource U hU hU').target.ι =
      X.homOfLE hU' ≫ e.iso.hom ≫ e.target.ι := by
  simp [Scheme.PartialIso.restrictSource, reassoc_of% isoOfLE_inv_ι']

private theorem restrictSource_target_le (e : X.PartialIso Y) (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').target ≤ e.target := by
  change e.target.ι ''ᵁ _ ≤ e.target
  exact (Scheme.Hom.image_le_opensRange _ _).trans (by simp)

private theorem restrictSource_iso_hom_homOfLE (e : X.PartialIso Y) (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').iso.hom ≫ Y.homOfLE (restrictSource_target_le e U hU hU') =
      X.homOfLE hU' ≫ e.iso.hom := by
  refine (cancel_mono e.target.ι).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ (Scheme.homOfLE_ι _ _)).trans
    ((restrictSource_iso_hom_ι e U hU hU').trans (Category.assoc _ _ _).symm))

private theorem restrictTarget_source_le (e : X.PartialIso Y) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) :
    (e.restrictTarget V hV hV').source ≤ e.source :=
  restrictSource_target_le e.symm V hV hV'

private theorem restrictTarget_iso_hom_ι (e : X.PartialIso Y) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) :
    (e.restrictTarget V hV hV').iso.hom ≫ V.ι =
      X.homOfLE (restrictTarget_source_le e V hV hV') ≫ e.iso.hom ≫ e.target.ι := by
  have h2 := restrictSource_iso_hom_homOfLE e.symm V hV hV'
  change (e.symm.restrictSource V hV hV').iso.inv ≫ V.ι = _
  refine (Iso.inv_comp_eq _).2 ?_
  refine Eq.trans ?_ ((reassoc_of% h2) (e.iso.hom ≫ e.target.ι)).symm
  exact (by simp : V.ι = Y.homOfLE hV' ≫ e.iso.inv ≫ e.iso.hom ≫ e.target.ι)

private theorem isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

private theorem comp_toRationalMap_eq [IsIntegral X] [Nonempty Y]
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

private theorem toRationalMap_trans'_eq [IsIntegral X] [Nonempty Y] (f : X.PartialIso Y)
    (g : Y.PartialIso Z) (F : X.PartialIso Y) (G : Y.PartialIso Z) (e : F.target = G.source)
    (hFs : F.source ≤ f.source) (hGs : G.source ≤ g.source)
    (hF : F.iso.hom ≫ F.target.ι = X.homOfLE hFs ≫ f.iso.hom ≫ f.target.ι)
    (hG : G.iso.hom ≫ G.target.ι = Y.homOfLE hGs ≫ g.iso.hom ≫ g.target.ι) :
    haveI := isDominant_toPartialMap_hom f
    (F.trans' G e).toRationalMap = f.toRationalMap.comp g.toRationalMap := by
  haveI := isDominant_toPartialMap_hom f
  have hFs' : F.source ≤ f.toPartialMap.domain := hFs
  have hGs' : G.source ≤ g.toPartialMap.domain := hGs
  rw [comp_toRationalMap_eq f.toPartialMap g.toPartialMap (O := F.source) F.dense_source hFs'
    (F.iso.hom ≫ (Y.isoOfEq e).hom ≫ Y.homOfLE hGs') (by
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

private theorem toRationalMap_trans [IsIntegral X] [Nonempty Y] (f : X.PartialIso Y)
    (g : Y.PartialIso Z) [f.toRationalMap.IsDominant] :
    (f.trans g).toRationalMap = f.toRationalMap.comp g.toRationalMap := by
  have hV := f.dense_target.inter_of_isOpen_right g.dense_source g.source.2
  haveI := isDominant_toPartialMap_hom f
  exact toRationalMap_trans'_eq f g _ _ rfl (restrictTarget_source_le f _ hV inf_le_left)
    inf_le_right (restrictTarget_iso_hom_ι f _ hV inf_le_left)
    (restrictSource_iso_hom_ι g _ hV inf_le_right)

/-- The composite of two birational maps is birational. -/
private theorem isBirational_comp [IsIntegral X] [Nonempty Y] {ϕ : X.RationalMap Y}
    [ϕ.IsDominant] {φ : Y.RationalMap Z} (h₁ : Mori.RationalMap.IsBirational ϕ)
    (h₂ : Mori.RationalMap.IsBirational φ) : Mori.RationalMap.IsBirational (ϕ.comp φ) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, toRationalMap_trans e₁ e₂⟩

/-- Composing partial maps commutes with composing with a morphism. -/
private theorem comp_compHom_partial [PreirreducibleSpace X] [Nonempty Y] {T : Scheme.{u}}
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) (q : Z ⟶ T) :
    (f.comp g).compHom q = f.comp (g.compHom q) := by
  show (⟨f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain, (f.comp g).dense_domain,
      ((f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain ≫ g.hom) ≫ q⟩ :
        X.PartialMap T) =
    ⟨f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain, (f.comp g).dense_domain,
      (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain ≫ g.hom ≫ q⟩
  simp only [Category.assoc]

/-- Composing rational maps commutes with composing with a morphism. -/
private theorem comp_compHom [PreirreducibleSpace X] [Nonempty Y] {T : Scheme.{u}}
    (f : X.RationalMap Y) [f.IsDominant] (g : Y.RationalMap Z) (q : Z ⟶ T) :
    (f.comp g).compHom q = f.comp (g.compHom q) := by
  obtain ⟨g', rfl⟩ := Quotient.exists_rep g
  have hg : (⟦g'⟧ : Y.RationalMap Z) = g'.toRationalMap := rfl
  rw [hg, Scheme.RationalMap.comp_def, ← Scheme.RationalMap.compHom_toRationalMap,
    comp_compHom_partial, ← Scheme.RationalMap.compHom_toRationalMap g' q,
    Scheme.RationalMap.comp_def]

end Helpers

/-- **Composition of birational contractions.** If `ϕ : X ⤏ Y` and `φ : Y ⤏ Z` are birational
contractions over `U`, with `X` a normal variety and `U` separated, then `φ ∘ ϕ : X ⤏ Z` is a
birational contraction over `U`. -/
@[mmp "lem_bcv_model_composition_contraction"]
public theorem IsBirationalContractionOver.comp
    {k : Type u} [Field k] {X Y Z U : Scheme.{u}} [IsIntegral X] [Nonempty Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)}
    {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U} {ϕ : X.RationalMap Y} [ϕ.IsDominant]
    {φ : Y.RationalMap Z} (hϕ : IsBirationalContractionOver π πY ϕ)
    (hφ : IsBirationalContractionOver πY πZ φ) (hX : Mori.IsNormalVariety k sX) :
    IsBirationalContractionOver π πZ (ϕ.comp φ) := by
  haveI : Y.IsSeparated := isSeparated_of_isGrothendieckProjective hϕ.isGrothendieckProjective_target
  haveI : Z.IsSeparated := isSeparated_of_isGrothendieckProjective hφ.isGrothendieckProjective_target
  have hover : Flips.RationalMap.IsOver π πZ (ϕ.comp φ) := by
    unfold Flips.RationalMap.IsOver
    rw [comp_compHom, hφ.isOver, Scheme.RationalMap.comp_toRationalMap]
    exact hϕ.isOver
  refine ⟨hϕ.isGrothendieckProjective, hφ.isGrothendieckProjective_target,
    isBirational_comp hϕ.isBirational hφ.isBirational, hover,
    isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hX
      hφ.isGrothendieckProjective_target hover, ?_⟩
  intro F hF
  obtain ⟨Q, hQ⟩ : ∃ Q, Mori.RationalMap.transformPrimeDivisor φ Q = some F := by
    by_contra hne
    exact hφ.not_isInverseExceptional F fun Q hQ => hne ⟨Q, hQ⟩
  obtain ⟨P, hP⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor ϕ P = some Q := by
    by_contra hne
    exact hϕ.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
  exact hF P (transformPrimeDivisor_comp_eq_some hP hQ)

end MMP.BCHM.RationalMap
