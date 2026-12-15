module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics

/-!
# Isomorphisms near strict transforms of a prime divisor

Let `π : X ⟶ U`, `π₁ : Y₁ ⟶ U` and `π₂ : Y₂ ⟶ U` be projective morphisms, `φ₁ : X ⤏ Y₁` and
`φ₂ : X ⤏ Y₂` birational contractions over `U`, and `T` a prime divisor of `X` whose transforms
`T₁ = φ₁_* T` and `T₂ = φ₂_* T` are prime divisors. Let `χ = φ₂ ∘ φ₁⁻¹`, and suppose `χ` is
defined on an open `O₁ ⊇ T₁` of `Y₁` and restricts there to an isomorphism `ι : O₁ ≅ O₂` onto an
open `O₂` of `Y₂`. Then `ι(T₁) = T₂`.

The schemes `Y₁` and `Y₂` are separated, being projective over the separated `U`, so `φ₁` sends
the generic point `η_T` of `T` to the generic point `ξ₁` of `T₁`. Composing a representative of
`φ₁` defined at `η_T` with the representative of `χ` restricting to `ι` gives a representative of
`φ₂` sending `η_T` to `ι(ξ₁)`; as `Y₂` is separated, every representative of `φ₂` defined at
`η_T` sends `η_T` to `ι(ξ₁)`, and `T₂` is the closure of `ι(ξ₁)`. The map `ι` is a morphism over
`U`, since `χ` is a map over `U` and `Y₁` is reduced, and `T₁` is proper over `U`; so `ι(T₁)` is
closed in `Y₂`, which is separated over `U`. Being the closure of `ι(ξ₁)`, the set `ι(T₁)` is `T₂`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.image_support_eq_of_restrict_eq_iso`: `ι(T₁) = T₂`.

## Implementation notes

The composite `χ = φ₂ ∘ φ₁⁻¹` is described by `χ ∘ φ₁ = φ₂`, with Mathlib's
`AlgebraicGeometry.Scheme.RationalMap.comp`; since `φ₁` is birational, `χ` is determined by
`χ ∘ φ₁ = φ₂`. The composite is formed for a dominant first factor, which `φ₁` is as a birational
map; the dominance of `φ₁` is the instance argument `[φ₁.IsDominant]`.

That `χ` is defined on `O₁` and restricts there to `ι` is the existence of a representative of
`χ` whose domain contains `O₁` and whose restriction to `O₁` is `ι` followed by the inclusion of
`O₂`, as in `Mori.RationalMap.IsIsoNear`; the conclusion is about `ι` itself, so the existential
of `Mori.RationalMap.IsIsoNear` is unpacked. The image `ι(T₁)` is a subset of `Y₂`.

In [BCHM], `U` is a normal projective variety and `X`, `Y₁`, `Y₂` are normal varieties, and
`ι(ξ₁)` is identified with the generic point `ξ₂` of `T₂` through the local rings of `X`, `Y₁`
and `Y₂` at the generic points of `T`, `T₁` and `T₂`, which are discrete valuation rings. The
formalization assumes only `U` separated and `X`, `Y₁` integral: projectivity over the separated
`U` makes `Y₁` and `Y₂` separated and `T₁` proper over `U`, and `ι(ξ₁) = ξ₂` then follows
directly from the definition of the transform `Mori.RationalMap.transformPrimeDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

/-- A projective morphism to a separated scheme has separated source. -/
private theorem isSeparated_source_of_isGrothendieckProjective {Y U : Scheme.{u}} [U.IsSeparated]
    {πY : Y ⟶ U} (h : IsGrothendieckProjective πY) : Y.IsSeparated := by
  haveI : IsProper πY := IsProjective.isProper h
  refine ⟨?_⟩
  have h1 : IsSeparated (πY ≫ Limits.terminal.from U) := inferInstance
  rwa [Limits.terminal.comp_from] at h1

/-- If a representative `g` of `f` is defined at the generic point of `D` and `f_* D = E`, then
the generic point of `E` is the image of the generic point of `D`. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some {X Y : Scheme.{u}} [IsReduced X]
    [Y.IsSeparated] {f : X.RationalMap Y} {D : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (hE : Mori.RationalMap.transformPrimeDivisor f D = some E) {g : X.PartialMap Y}
    (hg : g.toRationalMap = f) (hηg : D.genericPoint ∈ g.domain) :
    E.genericPoint = g.hom ⟨D.genericPoint, hηg⟩ := by
  have hZeq : (D.idealSheaf.support : Set X) = closure {D.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure D
  have hZ : closure ((D.idealSheaf.support : Set X) ∩ g.domain) = D.idealSheaf.support := by
    refine le_antisymm (closure_minimal Set.inter_subset_left D.idealSheaf.support.isClosed) ?_
    rw [hZeq]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨subset_closure rfl, hηg⟩)
  have htr := MMP.Positivity.closure_image_eq_transform g hg D.idealSheaf.support hZ
  have hS : closure (g.hom '' (g.domain.ι ⁻¹' (D.idealSheaf.support : Set X))) =
      closure {g.hom ⟨D.genericPoint, hηg⟩} := by
    refine le_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨q, hq, rfl⟩
      rw [Set.mem_preimage, hZeq] at hq
      have hspec : D.genericPoint ⤳ g.domain.ι q := specializes_iff_mem_closure.mpr hq
      have hspec' : (⟨D.genericPoint, hηg⟩ : g.domain.toScheme) ⤳ q :=
        g.domain.ι.isOpenEmbedding.isInducing.specializes_iff.mp
          (by rwa [Scheme.Opens.ι_apply])
      have := hspec'.map g.hom.continuous
      exact specializes_iff_mem_closure.mp this
    · rintro _ rfl
      have hηZ : D.genericPoint ∈ (D.idealSheaf.support : Set X) := by
        rw [hZeq]
        exact subset_closure rfl
      exact subset_closure ⟨⟨D.genericPoint, hηg⟩, hηZ, rfl⟩
  have hsupp : (E.support : Set Y) = closure {g.hom ⟨D.genericPoint, hηg⟩} := by
    rw [MMP.Mori.RationalMap.support_transformPrimeDivisor hE, ← htr,
      TopologicalSpace.Closeds.coe_closure, hS]
  have h2 : (E.support : Set Y) = closure {E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E
  rw [h2] at hsupp
  exact (inseparable_iff_closure_eq.mpr hsupp).eq

/-- The value of a composite of partial maps at a point. -/
private theorem comp_hom_apply {X Y Z : Scheme.{u}} [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) (x : X) (hx : x ∈ f.domain)
    (hfx : f.hom ⟨x, hx⟩ ∈ g.domain) :
    ∃ h : x ∈ (f.comp g).domain, (f.comp g).hom ⟨x, h⟩ = g.hom ⟨f.hom ⟨x, hx⟩, hfx⟩ := by
  let V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain
  let q : V.toScheme := ⟨⟨x, hx⟩, hfx⟩
  have hmem : x ∈ f.domain.ι ''ᵁ V := ⟨⟨x, hx⟩, hfx, rfl⟩
  refine ⟨hmem, ?_⟩
  let p : (f.domain.ι ''ᵁ V).toScheme := ⟨x, hmem⟩
  have h1 : (f.domain.ι.isoImage V).hom q = p := by
    apply Subtype.ext
    have := (Scheme.Hom.comp_apply (f.domain.ι.isoImage V).hom (f.domain.ι ''ᵁ V).ι q).symm
    rw [Scheme.Hom.isoImage_hom_ι, Scheme.Hom.comp_apply] at this
    simp only [Scheme.Opens.ι_apply] at this
    exact this
  have h2 : (f.domain.ι.isoImage V).inv p = q := by
    rw [← h1, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have key : ((f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain ≫ g.hom) p =
      g.hom ⟨f.hom ⟨x, hx⟩, hfx⟩ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2]
    congr 1
    apply Subtype.ext
    have := (Scheme.Hom.comp_apply (f.hom ∣_ g.domain) g.domain.ι q).symm
    rw [morphismRestrict_ι, Scheme.Hom.comp_apply] at this
    simp only [Scheme.Opens.ι_apply] at this
    exact this
  exact key

/-- If a partial map `f` and the composite `f.comp g` are over `U`, then so is `g`, as soon as
`f` is dominant and the source of `g` is reduced. -/
private theorem hom_comp_eq_of_comp {X Y₁ Y₂ U : Scheme.{u}} [PreirreducibleSpace X]
    [Nonempty Y₁] [IsReduced Y₁] [U.IsSeparated] {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U}
    (f : X.PartialMap Y₁) [IsDominant f.hom] (g : Y₁.PartialMap Y₂)
    (hf : f.hom ≫ π₁ = f.domain.ι ≫ π)
    (hh : (f.comp g).hom ≫ π₂ = (f.comp g).domain.ι ≫ π) :
    g.hom ≫ π₂ = g.domain.ι ≫ π₁ := by
  let V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain
  haveI : IsDominant (f.hom ∣_ g.domain) := IsZariskiLocalAtTarget.restrict ‹_› g.domain
  haveI : IsReduced g.domain.toScheme := inferInstance
  refine ext_of_isDominant_of_isSeparated (Limits.terminal.from U)
    (Limits.terminal.hom_ext _ _) (f.hom ∣_ g.domain) ?_
  have hh' : ((f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain ≫ g.hom) ≫ π₂ =
      (f.domain.ι ''ᵁ V).ι ≫ π := hh
  have h1 : (f.domain.ι.isoImage V).inv ≫ (f.hom ∣_ g.domain ≫ g.hom ≫ π₂) =
      (f.domain.ι.isoImage V).inv ≫ (V.ι ≫ f.domain.ι ≫ π) := by
    rw [Scheme.Hom.isoImage_inv_ι_assoc, ← hh']
    simp only [Category.assoc]
  have h2 := (cancel_epi (f.domain.ι.isoImage V).inv).mp h1
  rw [h2]
  simp only [← Category.assoc, morphismRestrict_ι]
  simp only [Category.assoc, hf]
  rfl

/-- The image of a closed subset of the source of a proper morphism `π₁`, contained in an open
`O₁`, under a map `k : O₁ ⟶ Y₂` over `U` to the target of a proper morphism `π₂`, is closed. -/
private theorem isClosed_image_of_isProper {Y₁ Y₂ U : Scheme.{u}} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U}
    [IsProper π₁] [IsSeparated π₂] {O₁ : Y₁.Opens} (k : O₁.toScheme ⟶ Y₂)
    (hk : k ≫ π₂ = O₁.ι ≫ π₁) (I : Y₁.IdealSheafData) (hIO : (I.support : Set Y₁) ⊆ O₁) :
    IsClosed (k '' (O₁.ι ⁻¹' (I.support : Set Y₁))) := by
  have hr : Set.range I.subschemeι ⊆ Set.range O₁.ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Opens.range_ι]
    exact hIO
  let l : I.subscheme ⟶ O₁.toScheme := IsOpenImmersion.lift O₁.ι I.subschemeι hr
  have hl : l ≫ O₁.ι = I.subschemeι := IsOpenImmersion.lift_fac _ _ hr
  have hp : IsProper ((l ≫ k) ≫ π₂) := by
    rw [Category.assoc, hk, ← Category.assoc, hl]
    infer_instance
  haveI : IsProper (l ≫ k) := IsProper.of_comp (l ≫ k) π₂
  have hc : IsClosed (Set.range (l ≫ k)) := (l ≫ k).isClosedMap.isClosed_range
  convert hc using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : O₁.ι z ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hz
    obtain ⟨s, hs⟩ := hz'
    have hls : l s = z := by
      apply O₁.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hl]
      exact hs
    exact ⟨s, by rw [Scheme.Hom.comp_apply, hls]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨l s, ?_, by rw [Scheme.Hom.comp_apply]⟩
    change O₁.ι (l s) ∈ (I.support : Set Y₁)
    rw [← Scheme.Hom.comp_apply, hl, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨s, rfl⟩

/-- **An isomorphism near a strict transform carries it onto the strict transform.** Let
`φ₁ : X ⤏ Y₁` and `φ₂ : X ⤏ Y₂` be birational contractions over a separated `U`, and `T` a prime
divisor of `X` with transforms the prime divisors `T₁ = φ₁_* T` and `T₂ = φ₂_* T`. If the
rational map `χ` with `χ ∘ φ₁ = φ₂` is defined on an open `O₁ ⊇ T₁` and restricts there to an
isomorphism `ι : O₁ ≅ O₂` onto an open `O₂ ⊆ Y₂`, then `ι(T₁) = T₂`. -/
@[mmp "lem_bsl_iso_near_transform"]
public theorem image_support_eq_of_restrict_eq_iso {X Y₁ Y₂ U : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y₁] [U.IsSeparated]
    {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U}
    {φ₁ : X.RationalMap Y₁} {φ₂ : X.RationalMap Y₂} [φ₁.IsDominant]
    (hφ₁ : IsBirationalContractionOver π π₁ φ₁) (hφ₂ : IsBirationalContractionOver π π₂ φ₂)
    {T : Mori.PrimeDivisor X} {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT₁ : Mori.RationalMap.transformPrimeDivisor φ₁ T = some T₁)
    (hT₂ : Mori.RationalMap.transformPrimeDivisor φ₂ T = some T₂)
    {χ : Y₁.RationalMap Y₂} (hχ : φ₁.comp χ = φ₂)
    {O₁ : Y₁.Opens} {O₂ : Y₂.Opens} (hTO : (T₁.support : Set Y₁) ⊆ O₁)
    (ι : O₁.toScheme ≅ O₂.toScheme)
    (hι : ∃ g : Y₁.PartialMap Y₂, g.toRationalMap = χ ∧
      ∃ hO : O₁ ≤ g.domain, Y₁.homOfLE hO ≫ g.hom = ι.hom ≫ O₂.ι) :
    (ι.hom ≫ O₂.ι) '' (O₁.ι ⁻¹' (T₁.support : Set Y₁)) = (T₂.support : Set Y₂) := by
  haveI : Y₁.IsSeparated :=
    isSeparated_source_of_isGrothendieckProjective hφ₁.isGrothendieckProjective_target
  haveI : Y₂.IsSeparated :=
    isSeparated_source_of_isGrothendieckProjective hφ₂.isGrothendieckProjective_target
  haveI : IsProper π₁ := IsProjective.isProper hφ₁.isGrothendieckProjective_target
  haveI : IsProper π₂ := IsProjective.isProper hφ₂.isGrothendieckProjective_target
  letI : X.Over U := ⟨π⟩
  letI : Y₁.Over U := ⟨π₁⟩
  letI : Y₂.Over U := ⟨π₂⟩
  obtain ⟨g, hgχ, hOg, hιg⟩ := hι
  obtain ⟨f, hηf, hfφ⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hT₁).1
  subst hfφ hgχ
  haveI : IsDominant f.hom := (inferInstance : f.toRationalMap.IsDominant).out
  have hf : f.hom ≫ π₁ = f.domain.ι ≫ π := by
    have h1 : f.toRationalMap.IsOver U := Scheme.RationalMap.isOver_iff.mpr hφ₁.isOver
    exact Scheme.PartialMap.isOver_iff.mp
      (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h1)
  have hφ₂' : (f.comp g).toRationalMap = φ₂ :=
    (Scheme.RationalMap.toRationalMap_comp f g).symm.trans hχ
  have hh : (f.comp g).hom ≫ π₂ = (f.comp g).domain.ι ≫ π := by
    have h1 : (f.comp g).toRationalMap.IsOver U := by
      rw [hφ₂']
      exact Scheme.RationalMap.isOver_iff.mpr hφ₂.isOver
    exact Scheme.PartialMap.isOver_iff.mp
      (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h1)
  have hgU : g.hom ≫ π₂ = g.domain.ι ≫ π₁ := hom_comp_eq_of_comp f g hf hh
  have hk : (ι.hom ≫ O₂.ι) ≫ π₂ = O₁.ι ≫ π₁ := by
    rw [← hιg, Category.assoc, hgU, ← Category.assoc, Scheme.homOfLE_ι]
  have hξ : T₁.genericPoint = f.hom ⟨T.genericPoint, hηf⟩ :=
    genericPoint_eq_of_transformPrimeDivisor_eq_some hT₁ rfl hηf
  have hT₁eq : (T₁.support : Set Y₁) = closure {T₁.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure T₁
  have hT₂eq : (T₂.support : Set Y₂) = closure {T₂.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure T₂
  have hξO : T₁.genericPoint ∈ O₁ := hTO (by rw [hT₁eq]; exact subset_closure rfl)
  have hfx : f.hom ⟨T.genericPoint, hηf⟩ ∈ g.domain := by
    rw [← hξ]
    exact hOg hξO
  obtain ⟨hηh, hval⟩ := comp_hom_apply f g T.genericPoint hηf hfx
  have hy := genericPoint_eq_of_transformPrimeDivisor_eq_some hT₂ hφ₂' hηh
  let p : O₁.toScheme := ⟨T₁.genericPoint, hξO⟩
  have hgp : g.hom ⟨T₁.genericPoint, hOg hξO⟩ = (ι.hom ≫ O₂.ι) p := by
    have h1 : (Y₁.homOfLE hOg) p = ⟨T₁.genericPoint, hOg hξO⟩ :=
      Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [← h1, ← Scheme.Hom.comp_apply, hιg]
  have hy' : T₂.genericPoint = (ι.hom ≫ O₂.ι) p := by
    rw [hy, hval, ← hgp]
    congr 1
    exact Subtype.ext hξ.symm
  have hclosed : IsClosed ((ι.hom ≫ O₂.ι) '' (O₁.ι ⁻¹' (T₁.support : Set Y₁))) :=
    isClosed_image_of_isProper (π₁ := π₁) (π₂ := π₂) (ι.hom ≫ O₂.ι) hk T₁.idealSheaf hTO
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [hT₂eq, hy']
    rw [Set.mem_preimage, hT₁eq] at hz
    have hspec : T₁.genericPoint ⤳ O₁.ι z := specializes_iff_mem_closure.mpr hz
    have hspec' : p ⤳ z :=
      O₁.ι.isOpenEmbedding.isInducing.specializes_iff.mp (by rwa [Scheme.Opens.ι_apply])
    exact specializes_iff_mem_closure.mp (hspec'.map (ι.hom ≫ O₂.ι).continuous)
  · rw [hT₂eq, hy']
    refine closure_minimal (Set.singleton_subset_iff.mpr ⟨p, ?_, rfl⟩) hclosed
    change O₁.ι p ∈ (T₁.support : Set Y₁)
    rw [hT₁eq, Scheme.Opens.ι_apply]
    exact subset_closure rfl

end MMP.BCHM.RationalMap.IsBirationalContractionOver
