module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics

/-!
Helpers of card `lem_bsl_iso_near_transform`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_iso_near_transform` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_iso_near_transform

universe u

open CategoryTheory AlgebraicGeometry






/-- The value of a composite of partial maps at a point. -/
theorem comp_hom_apply {X Y Z : Scheme.{u}} [PreirreducibleSpace X] [Nonempty Y]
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
theorem hom_comp_eq_of_comp {X Y₁ Y₂ U : Scheme.{u}} [PreirreducibleSpace X]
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
theorem isClosed_image_of_isProper {Y₁ Y₂ U : Scheme.{u}} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U}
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
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hz
    obtain ⟨s, hs⟩ := hz'
    have hls : l s = z := by
      apply O₁.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hl]
      exact hs
    exact ⟨s, by rw [Scheme.Hom.comp_apply, hls]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨l s, ?_, by rw [Scheme.Hom.comp_apply]⟩
    show O₁.ι (l s) ∈ (I.support : Set Y₁)
    rw [← Scheme.Hom.comp_apply, hl, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨s, rfl⟩

end Helpers_lem_bsl_iso_near_transform
