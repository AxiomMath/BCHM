module

public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Partial isomorphisms built from isomorphisms of opens

An isomorphism `ι : O ≅ O'` between opens of preirreducible schemes `Z` and `Z'`, with `O`
nonempty, is a partial isomorphism `Z ⇢ Z'`: a nonempty open of a preirreducible space is dense,
and so is its image `O'`. Its rational map is that of any partial map `g` with `g|_O = ι`.

Partial isomorphisms `e₁ : Z ⇢ Z₁` and `e₂ : Z ⇢ Z₂` out of a common `Z` give the partial
isomorphism `e₁⁻¹ ∘ e₂ : Z₁ ⇢ Z₂`, defined on `e₁(e₁.source ∩ e₂.source)` and with image
`e₂(e₁.source ∩ e₂.source)`. If `ψ₁ = e₁ ∘ ψ` and `ψ₂ = e₂ ∘ ψ` for a dominant `ψ : X ⤏ Z`, then
`ψ₂ = (e₁⁻¹ ∘ e₂) ∘ ψ₁`.

We also record that the reduced closed subscheme `Supp D` of a divisor `D` has image `Supp D`.

## Main definitions

* `AlgebraicGeometry.Scheme.PartialIso.ofOpensIso`: the partial isomorphism given by an
  isomorphism of a nonempty open of `Z` onto an open of `Z'`.

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.isDominant_toRationalMap`: the rational map of a partial
  isomorphism is dominant.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_ofOpensIso`: the rational map of
  `ofOpensIso O O' ι h` is that of any partial map restricting to `ι` on `O`.
* `AlgebraicGeometry.Scheme.PartialIso.comp_toRationalMap_symm_trans_eq`: if `ψ ∘ e₁ = ψ₁` and
  `ψ ∘ e₂ = ψ₂`, then `ψ₁ ∘ (e₁⁻¹ ∘ e₂) = ψ₂` (composition written in diagrammatic order).
* `AlgebraicGeometry.Scheme.PartialIso.mem_symm_trans_source`,
  `AlgebraicGeometry.Scheme.PartialIso.mem_symm_trans_target`: the source and target of
  `e₁.symm.trans e₂` contain the images of `e₁.source ∩ e₂.source` under `e₁` and `e₂`.
* `MMP.Mori.DivisorWithCoeffs.range_suppIdeal_subschemeι`: the closed immersion of `Supp D`
  has image `Supp D`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace MMP.Mori.DivisorWithCoeffs

/-- The closed immersion of the reduced closed subscheme `Supp D` has image `Supp D`. -/
@[simp]
theorem range_suppIdeal_subschemeι {X : AlgebraicGeometry.Scheme.{u}} {R : Type*} [Zero R]
    (D : DivisorWithCoeffs R X) : Set.range D.suppIdeal.subschemeι = (D.supp : Set X) := by
  rw [suppIdeal, AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]; simp

end MMP.Mori.DivisorWithCoeffs

namespace AlgebraicGeometry.Scheme.PartialIso

variable {X Y Z Z' Z₁ Z₂ : Scheme.{u}}

/-- The rational map of a partial isomorphism is dominant. -/
theorem isDominant_toRationalMap (e : X.PartialIso Y) : e.toRationalMap.IsDominant :=
  (PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

/-- The partial isomorphism `Z ⇢ Z'` given by an isomorphism `ι : O ≅ O'` of a nonempty open of
the preirreducible `Z` onto an open of the preirreducible `Z'`; both opens are dense. -/
@[simps]
def ofOpensIso [PreirreducibleSpace Z] [PreirreducibleSpace Z'] (O : Z.Opens) (O' : Z'.Opens)
    (ι : O.toScheme ≅ O'.toScheme) (h : (O : Set Z).Nonempty) : Z.PartialIso Z' where
  source := O
  target := O'
  iso := ι
  dense_source := O.2.dense h
  dense_target := O'.2.dense (by
    obtain ⟨x, hx⟩ := h
    exact ⟨(ι.hom ⟨x, hx⟩).1, (ι.hom ⟨x, hx⟩).2⟩)

/-- The rational map of `ofOpensIso O O' ι h` is that of any partial map `g` which is defined on
`O` and agrees there with `ι`. -/
theorem toRationalMap_ofOpensIso [PreirreducibleSpace Z] [PreirreducibleSpace Z']
    (O : Z.Opens) (O' : Z'.Opens) (ι : O.toScheme ≅ O'.toScheme) (h : (O : Set Z).Nonempty)
    (g : Z.PartialMap Z') (hO : O ≤ g.domain) (hc : Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι) :
    (ofOpensIso O O' ι h).toRationalMap = g.toRationalMap := by
  change (ofOpensIso O O' ι h).toPartialMap.toRationalMap = _
  rw [PartialMap.toRationalMap_eq_iff]
  refine ⟨O, O.2.dense h, le_rfl, hO, ?_⟩
  simp [PartialMap.restrict, ofOpensIso, toPartialMap, hc]

/-- If `ψ ∘ e₁ = ψ₁` and `ψ ∘ e₂ = ψ₂` for partial isomorphisms `e₁ : Z ⇢ Z₁`, `e₂ : Z ⇢ Z₂`
(composites of rational maps in diagrammatic order), then `ψ₁ ∘ (e₁⁻¹ ∘ e₂) = ψ₂`: the composite
`e₁ ∘ e₁⁻¹` is the identity of `Z`. -/
theorem comp_toRationalMap_symm_trans_eq [PreirreducibleSpace X] [IsIntegral Z]
    [IsIntegral Z₁] {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ₁ : X.RationalMap Z₁}
    [ψ₁.IsDominant] {ψ₂ : X.RationalMap Z₂} (e₁ : Z.PartialIso Z₁) (e₂ : Z.PartialIso Z₂)
    (h₁ : ψ.comp e₁.toRationalMap = ψ₁) (h₂ : ψ.comp e₂.toRationalMap = ψ₂) :
    ψ₁.comp (e₁.symm.trans e₂).toRationalMap = ψ₂ := by
  have := e₁.isDominant_toRationalMap
  have := e₁.symm.isDominant_toRationalMap
  subst h₁ h₂
  rw [toRationalMap_trans, RationalMap.comp_assoc, ← RationalMap.comp_assoc e₁.toRationalMap,
    RationalMap.comp_eq_self_of_eq_id _ e₁.toRationalMap_comp_symm_toRationalMap]

/-- The source of `e₁⁻¹ ∘ e₂` contains the image under `e₁` of every point of
`e₁.source ∩ e₂.source`. -/
theorem mem_symm_trans_source (e₁ : Z.PartialIso Z₁) (e₂ : Z.PartialIso Z₂)
    (x : e₁.source.toScheme) (hx : e₁.source.ι x ∈ e₂.source) :
    e₁.target.ι (e₁.iso.hom x) ∈ (e₁.symm.trans e₂).source := by
  unfold trans
  simp only [trans', restrictTarget, restrictSource, symm]
  exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _
    (show x ∈ e₁.source.ι ⁻¹ᵁ (e₁.source ⊓ e₂.source) from ⟨x.2, hx⟩))

/-- The target of `e₁⁻¹ ∘ e₂` contains the image under `e₂` of every point of
`e₁.source ∩ e₂.source`. -/
theorem mem_symm_trans_target (e₁ : Z.PartialIso Z₁) (e₂ : Z.PartialIso Z₂)
    (x : e₂.source.toScheme) (hx : e₂.source.ι x ∈ e₁.source) :
    e₂.target.ι (e₂.iso.hom x) ∈ (e₁.symm.trans e₂).target := by
  unfold trans
  simp only [trans', restrictTarget, restrictSource, symm]
  exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _
    (show x ∈ e₂.source.ι ⁻¹ᵁ (e₁.source ⊓ e₂.source) from ⟨hx, x.2⟩))

end AlgebraicGeometry.Scheme.PartialIso
