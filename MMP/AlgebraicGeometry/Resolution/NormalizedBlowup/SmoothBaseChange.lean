module
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.Blowup.FlatBaseChangeCanonicalLift
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.IrreducibleComponents

/-!
# Normalized blow-ups commute with smooth base change

Let `X` be a scheme, `I ⊆ 𝒪_X` an ideal sheaf, `Bl_I X` the blow-up of `X` along `I`,
`X_I = (Bl_I X)^ν` its normalization, the normalized blow-up of `X` along `I`, and `h : X' → X` a
smooth morphism. Then the normalized blow-up `X'_{h⁻¹I}` of `X'` along the inverse image ideal
`h⁻¹I · 𝒪_{X'}` is the fibre product `X_I ×_X X'` over `X'`. Indeed, blowing up commutes with
flat base change, so `Bl_{h⁻¹I} X' ≅ Bl_I X ×_X X'`, and normalization commutes with smooth base
change, so the normalization of `Bl_I X ×_X X'` is
`(Bl_I X)^ν ×_{Bl_I X} (Bl_I X ×_X X') = X_I ×_X X'`.

## Main results

* `exists_isPullback_normalizedBlowUp_comap_of_smooth`: for smooth `h : X' ⟶ X` there is a
  morphism `X'_{h⁻¹I} ⟶ X_I` making the square with the normalized blow-ups
  `X'_{h⁻¹I} ⟶ X'`, `X_I ⟶ X` and `h` cartesian.

## Implementation notes

The inverse image ideal `h⁻¹I · 𝒪_{X'}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`. The
isomorphism `X'_{h⁻¹I} ≅ X_I ×_X X'` over `X'` is stated as a cartesian square; the isomorphism
itself is `CategoryTheory.IsPullback.isoPullback`, and
`CategoryTheory.IsPullback.isoPullback_hom_snd` says it lies over `X'`. The square also records
the base-changed morphism `X'_{h⁻¹I} ⟶ X_I`.

No normality, variety or coherence hypothesis is imposed on `X`, `X'` or `I`: blowing up commutes
with flat base change for any ideal sheaf, and normalization (Stacks, Tag 035E) commutes with
smooth base change for any scheme whose quasi-compact opens have finitely many irreducible
components. The only hypotheses are that every quasi-compact open of `Bl_I X` and of
`Bl_{h⁻¹I} X'` has finitely many irreducible components, which is what is needed to form the two
normalized blow-ups `normalizedBlowUp`.

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
* [Stacks Project, Tag 07TD](https://stacks.math.columbia.edu/tag/07TD)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-! ### Normalization commutes with smooth base change

The cartesian normalization square of a smooth morphism (Stacks, Tag 07TD), proved from the
universal property of the normalization. -/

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

/-- **Normalized blow-ups commute with smooth base change.** For a smooth morphism
`h : X' ⟶ X` and an ideal sheaf `I` on `X`, the normalized blow-up `X'_{h⁻¹I} ⟶ X'` of `X'` along
`h⁻¹I · 𝒪_{X'}` is the base change of the normalized blow-up `X_I ⟶ X` along `h`: there is a
morphism `X'_{h⁻¹I} ⟶ X_I` making the square cartesian, so `X'_{h⁻¹I} ≅ X_I ×_X X'` over `X'`. -/
@[mmp "lem_tsr_normalized_blowup_base_change"]
public theorem exists_isPullback_normalizedBlowUp_comap_of_smooth {X X' : Scheme.{u}}
    (I : X.IdealSheafData) (h : X' ⟶ X) [Smooth h]
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (hI' : ∀ U : (blowUp (I.comap h)).Opens, IsCompact (U : Set (blowUp (I.comap h))) →
      (irreducibleComponents U).Finite) :
    ∃ φ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap h)) hI' ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI,
      IsPullback φ (normalizedBlowUp (I.comap h) hI') (normalizedBlowUp I hI) h := by
  have hflat : IsPullback (MMP.Resolution.canonicalLift h I) (blowUpToBase (I.comap h))
      (blowUpToBase I) h :=
    MMP.Resolution.isPullback_canonicalLift_blowUpToBase_of_flat I h
  haveI : Smooth (MMP.Resolution.canonicalLift h I) :=
    MorphismProperty.of_isPullback (P := @Smooth) hflat.flip inferInstance
  have hnorm := isPullback_normalizationSchemeMap_of_smooth_aux
    (MMP.Resolution.canonicalLift h I) hI
  exact ⟨_, hnorm.paste_vert hflat⟩

end MMP

end
