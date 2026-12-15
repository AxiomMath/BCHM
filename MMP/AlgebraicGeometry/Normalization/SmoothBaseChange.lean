module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField

/-!
# Normalization commutes with smooth base change

For a smooth morphism of schemes `φ : X₂ ⟶ X₁`, the base change along `φ` of the normalization
`ν₁ : X₁ᵛ ⟶ X₁` is the normalization of `X₂`: there is an isomorphism `X₂ ×_{X₁} X₁ᵛ ≅ X₂ᵛ` over
`X₂`. Here the normalization of a scheme is its relative normalization in the disjoint union of
the spectra of the residue fields at the generic points of its irreducible components.

## Main results

* `exists_iso_pullback_normalization_of_smooth`: for smooth `φ : X₂ ⟶ X₁` there is an isomorphism
  `X₂ ×_{X₁} X₁ᵛ ≅ X₂ᵛ` carrying the first projection to the normalization `ν₂` of `X₂`.

## Implementation notes

* Neither finite type over `ℂ` nor reducedness of `X₁` is assumed: the normalization commutes
  with smooth base change for every scheme whose quasi-compact opens have finitely many
  irreducible components. The normalizations `AlgebraicGeometry.Scheme.normalization` are only
  defined under this finiteness condition, and the statement takes proofs `hX₁` and `hX₂` of it
  for `X₁` and `X₂` as arguments. Every locally noetherian scheme, in particular every scheme
  locally of finite type over a field, satisfies it.
* "`X₂ ×_{X₁} X₁ᵛ ⟶ X₂` is the normalization of `X₂`" is stated as the existence of an
  isomorphism `e : X₂ ×_{X₁} X₁ᵛ ≅ X₂ᵛ` with `e ≫ ν₂` equal to the first projection.

## References

* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace MMP

private theorem mem_genericPoints_fiberι_aux {X Y : Scheme.{u}} (f : X ⟶ Y) {y : Y}
    (hy : y ∈ genericPoints Y) {z : f.fiber y}
    (hz : z ∈ genericPoints (f.fiber y)) :
    f.fiberι y z ∈ genericPoints X := by
  refine (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq
    (f.fiberι y z)).2 fun x hx ↦ ?_
  have hfz : f (f.fiberι y z) = y := by
    have hmem : f.fiberι y z ∈ f ⁻¹' {y} := (f.range_fiberι y).le ⟨z, rfl⟩
    exact hmem
  have hxy : f x = y :=
    (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq y).1 hy _
      (by simpa only [hfz] using hx.map f.continuous)
  have hlift : f.fiberι y ((f.fiberHomeo y).symm ⟨x, hxy⟩) = x :=
    Scheme.Hom.fiberι_fiberHomeo_symm f y ⟨x, hxy⟩
  have hspec : (f.fiberHomeo y).symm ⟨x, hxy⟩ ⤳ z :=
    (f.fiberι y).isEmbedding.isInducing.specializes_iff.mp (by rwa [hlift])
  rw [← hlift,
    (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq z).1 hz _ hspec]

private theorem mem_genericPoints_pullbackSnd_of_flat_aux {X Y Z : Scheme.{u}} (g : Z ⟶ Y)
    (φ : X ⟶ Y) [Flat φ]
    (hg : ∀ z : Z, z ∈ genericPoints Z → g z ∈ genericPoints Y)
    {w : ↥(pullback g φ)} (hw : w ∈ genericPoints ↥(pullback g φ)) :
    pullback.snd g φ w ∈ genericPoints X := by
  set ζ : Z := pullback.fst g φ w
  have hy : g ζ ∈ genericPoints Y :=
    hg ζ (mem_genericPoints_of_flat (pullback.fst g φ) hw)
  have hfac : (pullback.fst g φ).fiberι ζ ≫ pullback.snd g φ ≫ φ =
      ((pullback.fst g φ).fiberToSpecResidueField ζ ≫ Spec.map (g.residueFieldMap ζ)) ≫
        Y.fromSpecResidueField (g ζ) := by
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← pullback.condition, ← Category.assoc, ← Category.assoc,
      Scheme.Hom.fiber_fac (pullback.fst g φ) ζ]
  set μ : (pullback.fst g φ).fiber ζ ⟶ φ.fiber (g ζ) :=
    pullback.lift ((pullback.fst g φ).fiberι ζ ≫ pullback.snd g φ)
      ((pullback.fst g φ).fiberToSpecResidueField ζ ≫ Spec.map (g.residueFieldMap ζ))
      (by rw [Category.assoc]; exact hfac)
  have hsq : IsPullback μ ((pullback.fst g φ).fiberToSpecResidueField ζ)
      (φ.fiberToSpecResidueField (g ζ)) (Spec.map (g.residueFieldMap ζ)) :=
    isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback g φ).flip ζ
  have hfieldflat : Flat (Spec.map (g.residueFieldMap ζ)) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.Flat.of_isField (Field.toIsField (Y.residueField (g ζ))) _
  have hμflat : Flat μ :=
    MorphismProperty.of_isPullback (P := @Flat) hsq.flip hfieldflat
  set w' : (pullback.fst g φ).fiber ζ := ((pullback.fst g φ).fiberHomeo ζ).symm ⟨w, rfl⟩ with hw'
  have hw'generic : w' ∈ genericPoints ((pullback.fst g φ).fiber ζ) :=
    genericPoint_mem_fiber_of_genericPoint (pullback.fst g φ) w hw ζ rfl
  have hcomp : μ ≫ φ.fiberι (g ζ) = (pullback.fst g φ).fiberι ζ ≫ pullback.snd g φ :=
    pullback.lift_fst _ _ _
  have himage : φ.fiberι (g ζ) (μ w') = pullback.snd g φ w := by
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hw',
      Scheme.Hom.fiberι_fiberHomeo_symm]
  rw [← himage]
  exact mem_genericPoints_fiberι_aux φ hy (mem_genericPoints_of_flat μ hw'generic)

private theorem isPullback_normalizationSchemeMap_of_smooth_aux {X Y : Scheme.{u}} (φ : X ⟶ Y)
    [Smooth φ]
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite) :
    IsPullback
      (normalizationSchemeMap φ (finite_irreducibleComponents_of_smooth φ hY) hY)
      (X.normalization (finite_irreducibleComponents_of_smooth φ hY))
      (Y.normalization hY) φ := by
  have : IsNormal (Y.normalizationScheme hY) := Scheme.isNormal_normalizationScheme Y hY
  have hnormal : IsNormal (pullback (Y.normalization hY) φ) :=
    isNormal_of_smooth (pullback.fst (Y.normalization hY) φ)
  set hX := finite_irreducibleComponents_of_smooth φ hY
  have hsq : normalizationSchemeMap φ hX hY ≫ Y.normalization hY
      = X.normalization hX ≫ φ := normalizationSchemeMap_normalization φ hX hY
  have hXνnormal : IsNormal (X.normalizationScheme hX) := Scheme.isNormal_normalizationScheme X hX
  have hfstgen : ∀ {z : ↥(pullback (Y.normalization hY) φ)},
      z ∈ genericPoints ↥(pullback (Y.normalization hY) φ) →
      (pullback.fst (Y.normalization hY) φ ≫ Y.normalization hY) z ∈
        genericPoints Y := fun {z} hz ↦ by
    rw [Scheme.Hom.comp_apply]
    exact Scheme.normalization_mem_genericPoints Y hY
      (mem_genericPoints_of_flat (pullback.fst (Y.normalization hY) φ) hz)
  set lift : X.normalizationScheme hX ⟶ pullback (Y.normalization hY) φ :=
    pullback.lift (normalizationSchemeMap φ hX hY) (X.normalization hX) hsq with hliftdef
  obtain ⟨u, hu, -⟩ := Scheme.existsUnique_lift_normalization hX
    (pullback.snd (Y.normalization hY) φ)
    (fun η ↦ mem_genericPoints_pullbackSnd_of_flat_aux (Y.normalization hY) φ
      (fun _ hz ↦ Scheme.normalization_mem_genericPoints Y hY hz) η.2)
  have hunique := Scheme.existsUnique_lift_normalization hX (X.normalization hX)
    (fun η ↦ Scheme.normalization_mem_genericPoints X hX η.2)
  have hliftu : lift ≫ u = 𝟙 (X.normalizationScheme hX) :=
    hunique.unique (by rw [Category.assoc, hu, hliftdef, pullback.lift_snd])
      (Category.id_comp _)
  have huniqueY := Scheme.existsUnique_lift_normalization hY
    (pullback.fst (Y.normalization hY) φ ≫ Y.normalization hY)
    (fun η ↦ hfstgen η.2)
  have hfst : u ≫ normalizationSchemeMap φ hX hY = pullback.fst (Y.normalization hY) φ :=
    huniqueY.unique
      (by rw [Category.assoc, hsq, ← Category.assoc, hu, pullback.condition]) rfl
  have hulift : u ≫ lift = 𝟙 (pullback (Y.normalization hY) φ) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hliftdef, pullback.lift_fst, hfst, Category.id_comp]
    · rw [Category.assoc, hliftdef, pullback.lift_snd, hu, Category.id_comp]
  have : IsIso lift := ⟨u, hliftu, hulift⟩
  exact IsPullback.of_iso_pullback ⟨hsq⟩ (asIso lift)
    (by rw [asIso_hom, hliftdef, pullback.lift_fst])
    (by rw [asIso_hom, hliftdef, pullback.lift_snd])

/-- **Normalization commutes with smooth base change** (Stacks, Tag 03GV). For a smooth morphism
`φ : X₂ ⟶ X₁` with normalization `ν₁ : X₁ᵛ ⟶ X₁`, the projection `X₂ ×_{X₁} X₁ᵛ ⟶ X₂` is the
normalization of `X₂`: there is an isomorphism `X₂ ×_{X₁} X₁ᵛ ≅ X₂ᵛ` over `X₂`. -/
@[mmp "lem_tzn1_qt_normalization_smooth_base_change"]
public theorem exists_iso_pullback_normalization_of_smooth {X₁ X₂ : Scheme.{u}}
    (φ : X₂ ⟶ X₁) [Smooth φ]
    (hX₁ : ∀ U : X₁.Opens, IsCompact (U : Set X₁) → (irreducibleComponents U).Finite)
    (hX₂ : ∀ U : X₂.Opens, IsCompact (U : Set X₂) → (irreducibleComponents U).Finite) :
    ∃ e : pullback φ (X₁.normalization hX₁) ≅ X₂.normalizationScheme hX₂,
      e.hom ≫ X₂.normalization hX₂ = pullback.fst φ (X₁.normalization hX₁) := by
  have h := (isPullback_normalizationSchemeMap_of_smooth_aux φ hX₁).flip
  refine ⟨h.isoPullback.symm, ?_⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  exact (h.isoPullback_hom_fst).symm

end MMP
