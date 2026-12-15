module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePullback
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SmoothCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
import all MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionExists
import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection

/-!
# A residue transported along an isomorphism of divisors

Let `U` be a normal projective variety over `ℂ`, `π_k : Y_k ⟶ U` (`k = 1, 2`) projective
morphisms of normal varieties of dimension `n + 1` and `χ : Y₁ ⤏ Y₂` a small birational map over
`U`. Let `T₁` be a normal prime divisor of `Y₁` whose transform `T₂ = χ_* T₁` is a normal prime
divisor of `Y₂`, and suppose that the induced map `σ = χ_{T₁} : T₁ ⤏ T₂` is an isomorphism. Then
there are nonzero rational top forms `ω` on `Y₂`, `ρ₁` on `T₁` and `ρ₂` on `T₂` with
`ρ₂ = Res_{T₂} ω`, `ρ₁ = Res_{T₁} ω` for `ω` regarded as a form on `Y₁` through `χ`, and
`ρ₁ = σ^* ρ₂`.

## Main results

* `BCHM.RationalMap.IsSmallBirationalMapOver.exists_isTopFormResidue_of_isIso_inducedMap`:
  the forms `ω`, `ρ₁`, `ρ₂` exist.

## Implementation notes

The prime divisors `T_k` are schemes through their reduced structures `T_k.idealSheaf.subscheme`,
and `T₂ = χ_* T₁` is `Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂`. That the induced map
`BCHM.RationalMap.inducedMap` is an isomorphism means that it is represented by an isomorphism
`e : T₁ ≅ T₂` of schemes, and `σ^* ρ₂` is the image of `ρ₂` under the map of top forms induced by
`e^* : ℂ(T₂) → ℂ(T₁)`.

The form `ω` on `Y₂` is regarded as a form on `Y₁` through the identification of function fields
`θ : ℂ(Y₂) → ℂ(Y₁)` induced by `χ`: `Spec θ` followed by the generic point of `Y₂` is the
restriction of `χ` to the generic point of `Y₁`. The form on `Y₁` is the image of `ω` under the
map of top forms induced by `θ`. Both `θ` and `e^*` are `ℂ`-linear for the `ℂ`-structures of the
four varieties; this is part of the conclusion, and makes the two maps of top forms defined.

The dimension of `Y_k` is written `n + 1`, so that `ω` has degree `n + 1` and `ρ_k` degree `n`.
The varieties are over `ℂ`, where resolution of singularities is available. The separatedness of
`Y₂`, a consequence of its projectivity over the projective variety `U`, is an instance argument,
needed to form the induced map.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsSmallBirationalMapOver

open MMP.Mori

/-- **A residue transported along an isomorphism of divisors.** Let `π_k : Y_k ⟶ U` be projective
morphisms from normal varieties of dimension `n + 1` to a normal projective variety over `ℂ`,
`χ : Y₁ ⤏ Y₂` a small birational map over `U` with identification of function fields
`θ : ℂ(Y₂) → ℂ(Y₁)`, and `T₁` a normal prime divisor of `Y₁` with normal transform `T₂ = χ_* T₁`,
such that the induced map `σ : T₁ ⤏ T₂` is an isomorphism `e`. Then `θ` and `e^*` are
`ℂ`-linear, and there are nonzero rational top forms `ω` on `Y₂`, `ρ₁` on `T₁`, `ρ₂` on `T₂` with
`ρ₂ = Res_{T₂} ω`, `ρ₁ = Res_{T₁} (θ_* ω)` and `ρ₁ = σ^* ρ₂`. -/
@[mmp "lem_bsl_morphism_near_divisor_residue"]
public theorem exists_isTopFormResidue_of_isIso_inducedMap
    {U Y₁ Y₂ : Scheme.{0}}
    {sU : U ⟶ Spec (.of ℂ)} {s₁ : Y₁ ⟶ Spec (.of ℂ)} {s₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType s₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType s₂] [Y₂.IsSeparated]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hs₁ : π₁ ≫ sU = s₁) (hs₂ : π₂ ≫ sU = s₂)
    {n : ℕ} (hdim : topologicalKrullDim Y₂ = n + 1)
    {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    (θ : Y₂.functionField →+* Y₁.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y₂.fromSpecStalk (genericPoint Y₂) =
      χ.fromFunctionField)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂)
    [IsNormal T₁.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : e.hom.toRationalMap = inducedMap χ hT) :
    haveI := T₁.integral
    haveI := T₂.integral
    letI := functionFieldAlgebra s₁
    letI := functionFieldAlgebra s₂
    letI := functionFieldAlgebra (T₁.idealSheaf.subschemeι ≫ s₁)
    letI := functionFieldAlgebra (T₂.idealSheaf.subschemeι ≫ s₂)
    ∃ (hθk : θ.comp (algebraMap ℂ Y₂.functionField) = algebraMap ℂ Y₁.functionField)
      (hek : (functionFieldMap e.hom).comp
          (algebraMap ℂ T₂.idealSheaf.subscheme.functionField) =
        algebraMap ℂ T₁.idealSheaf.subscheme.functionField)
      (ω : RationalTopForms s₂ (n + 1))
      (ρ₁ : RationalTopForms (T₁.idealSheaf.subschemeι ≫ s₁) n)
      (ρ₂ : RationalTopForms (T₂.idealSheaf.subschemeι ≫ s₂) n),
      ω ≠ 0 ∧ ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧
      IsTopFormResidue s₂ T₂.idealSheaf.subschemeι ω ρ₂ ∧
      (letI := θ.toAlgebra;
        haveI : IsScalarTower ℂ Y₂.functionField Y₁.functionField := .of_algebraMap_eq' hθk.symm;
        IsTopFormResidue s₁ T₁.idealSheaf.subschemeι
          (topFormsMap ℂ Y₂.functionField Y₁.functionField (n + 1) ω) ρ₁) ∧
      (letI := (functionFieldMap e.hom).toAlgebra;
        haveI : IsScalarTower ℂ T₂.idealSheaf.subscheme.functionField
            T₁.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hek.symm;
        topFormsMap ℂ T₂.idealSheaf.subscheme.functionField
          T₁.idealSheaf.subscheme.functionField n ρ₂ = ρ₁) := by
  classical
  haveI := T₁.integral
  haveI := T₂.integral
  haveI : IsSeparated sU := hUn.1.toIsSeparated
  haveI : QuasiCompact sU := hUn.1.toQuasiCompact
  haveI : IsProper π₁ := hπ₁.isProper
  haveI : IsProper π₂ := hπ₂.isProper
  have hX : IsNormalVariety ℂ s₁ := by
    refine ⟨(MMP.Mori.isVariety_iff ℂ s₁).2 ⟨inferInstance, ?_, inferInstance, ?_⟩, inferInstance⟩
    · rw [← hs₁]; infer_instance
    · rw [← hs₁]; infer_instance
  have hY : IsNormalVariety ℂ s₂ := by
    refine ⟨(MMP.Mori.isVariety_iff ℂ s₂).2 ⟨inferInstance, ?_, inferInstance, ?_⟩, inferInstance⟩
    · rw [← hs₂]; infer_instance
    · rw [← hs₂]; infer_instance
  obtain ⟨W, p, q, hpq, R, hsmW, hR1, hR2, hsmR, f, g, hdomf, hcf, hcg, hind⟩ :=
    MMP.BCHM.RationalMap.exists_isCommonResolution_comp_inducedMap_eq hUp hX hY hπ₁ hπ₂ hs₁ hs₂
      hχ.isBirationalContractionOver.isBirational hχ.isBirationalContractionOver.isOver hT
  haveI := R.integral
  have hW : IsNormalVariety ℂ (p ≫ s₁) := hpq.isNormalVariety
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hWq : IsNormalVariety ℂ (q ≫ s₂) := by rw [hpq.comp_eq_comp]; exact hW
  have hpbir := hpq.isBirationalMorphism_fst
  have hqbir := hpq.isBirationalMorphism_snd
  haveI : IsDominant f := hdomf
  haveI : IsDominant p := hpbir.isDominant
  haveI : IsDominant q := hqbir.isDominant
  haveI : LocallyOfFiniteType (p ≫ s₁) := hW.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ s₂) := hWq.1.toLocallyOfFiniteType
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsNormal W := hW.2
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ s₁)
  have hS' : Set.range T₁.idealSheaf.subschemeι.base = (T₁.support : Set Y₁) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hT' : Set.range T₂.idealSheaf.subschemeι.base = (T₂.support : Set Y₂) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hR' : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hηS := MMP.BCHM.IsRestrictionSetting.map_genericPoint_eq_of_range_r
    T₁.idealSheaf.subschemeι T₁ hS'
  have hηT := MMP.BCHM.IsRestrictionSetting.map_genericPoint_eq_of_range_r
    T₂.idealSheaf.subschemeι T₂ hT'
  have hηR := MMP.BCHM.IsRestrictionSetting.map_genericPoint_eq_of_range_r
    R.idealSheaf.subschemeι R hR'
  have hP' : Flips.birationalInverseTransform p hpbir (Finsupp.single T₁ (1 : ℤ)) =
      Finsupp.single R 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hR1 1
  have hQ' : Flips.birationalInverseTransform q hqbir (Finsupp.single T₂ (1 : ℤ)) =
      Finsupp.single R 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hR2 1
  obtain ⟨heqq, -⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hY q hWq hqbir hQ'
  haveI : IsDominant g := by
    have hgη : g (genericPoint R.idealSheaf.subscheme) = genericPoint T₂.idealSheaf.subscheme := by
      apply T₂.idealSheaf.subschemeι.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hcg, Scheme.Hom.comp_apply, hηR, heqq, hηT]
    rw [isDominant_iff]
    intro y
    have hy : y ∈ closure ({genericPoint T₂.idealSheaf.subscheme} :
        Set T₂.idealSheaf.subscheme) := by
      rw [(genericPoint_spec _).def]; trivial
    have hmem : genericPoint T₂.idealSheaf.subscheme ∈
        Set.range (g : R.idealSheaf.subscheme → T₂.idealSheaf.subscheme) := ⟨_, hgη⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  have hbf := MMP.BCHM.IsRestrictionSetting.functionFieldMap_bijective_of_strictTransform_r
    hX hW hpbir hP' hηS hηR hcf
  have hbg := MMP.BCHM.IsRestrictionSetting.functionFieldMap_bijective_of_strictTransform_r
    hY hWq hqbir hQ' hηT hηR hcg
  have hdimY₁ : topologicalKrullDim Y₁ = n + 1 :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective s₁ p
      hpbir.functionFieldMap_bijective).symm.trans
      ((MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective s₂ q
        hqbir.functionFieldMap_bijective).trans hdim)
  obtain ⟨σ, ρ, hσ, hρ, hres⟩ :=
    MMP.Mori.exists_isTopFormResidue s₁ T₁.idealSheaf.subschemeι T₁ hηS (n := n) hdimY₁
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  obtain ⟨θ', hθb, hθ', hθ'spec⟩ := MMP.Mori.exists_functionField_ringHom_of_spec_comp_eq
    χ.fromFunctionField p q hpbir.functionFieldMap_bijective hqbir.functionFieldMap_bijective
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      χ p q h₀ hinv hcomp)
  have hθθ' : θ = θ' := by
    have h : Spec.map (CommRingCat.ofHom θ) = Spec.map (CommRingCat.ofHom θ') := by
      rw [← cancel_mono (Y₂.fromSpecStalk (genericPoint Y₂)), hθ, hθ'spec]
    exact congrArg (fun r => r.hom) (Spec.map_injective h)
  subst hθθ'
  letI := functionFieldAlgebra s₁
  letI := functionFieldAlgebra s₂
  letI := functionFieldAlgebra (p ≫ s₁)
  letI := functionFieldMapAlgebra p
  letI := functionFieldMapAlgebra q
  haveI hTp := isScalarTower_functionFieldMap s₁ p
  haveI hTq : IsScalarTower ℂ Y₂.functionField W.functionField := by
    have h := isScalarTower_functionFieldMap s₂ q
    rwa [hpq.comp_eq_comp] at h
  letI := functionFieldAlgebra (T₁.idealSheaf.subschemeι ≫ s₁)
  letI := functionFieldAlgebra (T₂.idealSheaf.subschemeι ≫ s₂)
  letI := functionFieldAlgebra (R.idealSheaf.subschemeι ≫ p ≫ s₁)
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra g
  haveI hTf : IsScalarTower ℂ T₁.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField := by
    have h := isScalarTower_functionFieldMap (T₁.idealSheaf.subschemeι ≫ s₁) f
    rwa [← Category.assoc, hcf, Category.assoc] at h
  haveI hTg : IsScalarTower ℂ T₂.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField := by
    have h := isScalarTower_functionFieldMap (T₂.idealSheaf.subschemeι ≫ s₂) g
    rwa [← Category.assoc, hcg, Category.assoc, hpq.comp_eq_comp] at h
  have hθk : θ.comp (algebraMap ℂ Y₂.functionField) = algebraMap ℂ Y₁.functionField := by
    apply RingHom.ext
    intro c
    apply hpbir.functionFieldMap_bijective.1
    change functionFieldMap p (θ (algebraMap ℂ Y₂.functionField c)) =
      functionFieldMap p (algebraMap ℂ Y₁.functionField c)
    have h1 : functionFieldMap p (θ (algebraMap ℂ Y₂.functionField c)) =
        algebraMap ℂ W.functionField c := by
      have := congrArg (fun r => r (algebraMap ℂ Y₂.functionField c)) hθ'
      simp only [RingHom.comp_apply] at this
      rw [this]
      exact (IsScalarTower.algebraMap_apply ℂ Y₂.functionField W.functionField c).symm
    have h2 : functionFieldMap p (algebraMap ℂ Y₁.functionField c) =
        algebraMap ℂ W.functionField c :=
      (IsScalarTower.algebraMap_apply ℂ Y₁.functionField W.functionField c).symm
    rw [h1, h2]
  have e1 : Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
      (inducedMap χ hT).fromFunctionField =
      R.idealSheaf.subscheme.fromSpecStalk (genericPoint R.idealSheaf.subscheme) ≫ g := by
    have := congrArg Scheme.RationalMap.fromFunctionField hind
    rwa [Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at this
  have hcompfg : (functionFieldMap f).comp (functionFieldMap e.hom) = functionFieldMap g := by
    have h : Spec.map (CommRingCat.ofHom (functionFieldMap g)) ≫
        T₂.idealSheaf.subscheme.fromSpecStalk (genericPoint T₂.idealSheaf.subscheme) =
        Spec.map (CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap e.hom))) ≫
        T₂.idealSheaf.subscheme.fromSpecStalk (genericPoint T₂.idealSheaf.subscheme) := by
      have hsp : Spec.map (CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap e.hom))) =
          Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
            Spec.map (CommRingCat.ofHom (functionFieldMap e.hom)) := by
        rw [← Spec.map_comp]; rfl
      rw [hsp, Category.assoc, functionFieldMap_fromSpecStalk e.hom, ← Category.assoc,
        functionFieldMap_fromSpecStalk g]
      rw [← he, Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at e1
      rw [← e1, Category.assoc]
    have h' := Spec.map_injective ((cancel_mono _).1 h)
    exact (congrArg (fun r => r.hom) h').symm
  have hek : (functionFieldMap e.hom).comp
      (algebraMap ℂ T₂.idealSheaf.subscheme.functionField) =
      algebraMap ℂ T₁.idealSheaf.subscheme.functionField := by
    apply RingHom.ext
    intro c
    apply hbf.1
    change functionFieldMap f (functionFieldMap e.hom (algebraMap ℂ T₂.idealSheaf.subscheme.functionField c)) =
      functionFieldMap f (algebraMap ℂ T₁.idealSheaf.subscheme.functionField c)
    have h1 : functionFieldMap f (functionFieldMap e.hom
        (algebraMap ℂ T₂.idealSheaf.subscheme.functionField c)) =
        algebraMap ℂ R.idealSheaf.subscheme.functionField c := by
      have := congrArg (fun r => r (algebraMap ℂ T₂.idealSheaf.subscheme.functionField c)) hcompfg
      simp only [RingHom.comp_apply] at this
      rw [this]
      exact (IsScalarTower.algebraMap_apply ℂ T₂.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField c).symm
    have h2 : functionFieldMap f (algebraMap ℂ T₁.idealSheaf.subscheme.functionField c) =
        algebraMap ℂ R.idealSheaf.subscheme.functionField c :=
      (IsScalarTower.algebraMap_apply ℂ T₁.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField c).symm
    rw [h1, h2]
  letI : Algebra Y₂.functionField Y₁.functionField := θ.toAlgebra
  haveI hTθ : IsScalarTower ℂ Y₂.functionField Y₁.functionField := .of_algebraMap_eq' hθk.symm
  haveI hTθ' : IsScalarTower Y₂.functionField Y₁.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => (congrArg (fun r => r c) hθ').symm
  obtain ⟨σY, hσY⟩ := MMP.Mori.topFormsMap_surjective_of_bijective
    (k := ℂ) (K := Y₂.functionField) (L := Y₁.functionField) hθb (n + 1) σ
  have heqσ : topFormsMap ℂ Y₁.functionField W.functionField (n + 1) σ =
      topFormsMap ℂ Y₂.functionField W.functionField (n + 1) σY := by
    rw [← hσY, MMP.Threefold.Mori.Helpers.topFormsMap_comp]
  have hσY0 : σY ≠ 0 := by
    rintro rfl
    have h2 : topFormsMap ℂ Y₁.functionField W.functionField (n + 1) σ = 0 :=
      heqσ.trans (map_zero _)
    exact hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := Y₁.functionField) (L := W.functionField) hpbir.functionFieldMap_bijective (n + 1)
      (h2.trans (map_zero _).symm))
  have hρf0 : topFormsMap ℂ T₁.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField n ρ ≠ 0 := fun h2 =>
    hρ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := T₁.idealSheaf.subscheme.functionField) (L := R.idealSheaf.subscheme.functionField)
      hbf n (h2.trans (map_zero _).symm))
  obtain ⟨ρT, hρT⟩ := MMP.Mori.topFormsMap_surjective_of_bijective (k := ℂ)
    (K := T₂.idealSheaf.subscheme.functionField) (L := R.idealSheaf.subscheme.functionField)
    hbg n
    (topFormsMap ℂ T₁.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField n ρ)
  have hρT0 : ρT ≠ 0 := by
    rintro rfl
    exact hρf0 (hρT.symm.trans (map_zero _))
  have hresW : IsTopFormResidue (p ≫ s₁) R.idealSheaf.subschemeι
      (topFormsMap ℂ Y₁.functionField W.functionField (n + 1) σ)
      (topFormsMap ℂ T₁.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField n ρ) :=
    IsTopFormResidue.pullback_strictTransform hX hW hpbir hP' hηS hηR hcf hres
  have hresW' : IsTopFormResidue (p ≫ s₁) R.idealSheaf.subschemeι
      (topFormsMap ℂ Y₂.functionField W.functionField (n + 1) σY)
      (topFormsMap ℂ T₂.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField n ρT) := by
    rw [← heqσ, hρT]; exact hresW
  have hresT : IsTopFormResidue s₂ T₂.idealSheaf.subschemeι σY ρT :=
    MMP.BCHM.IsRestrictionSetting.isTopFormResidue_of_pullback_strictTransform_sW hY
      hpq.comp_eq_comp hWq hqbir hQ' hηT hηR hcg hbg hresW'
  refine ⟨hθk, hek, σY, ρ, ρT, hσY0, hρ, hρT0, hresT, ?_, ?_⟩
  · rw [hσY]; exact hres
  · letI : Algebra T₂.idealSheaf.subscheme.functionField T₁.idealSheaf.subscheme.functionField :=
      (functionFieldMap e.hom).toAlgebra
    haveI : IsScalarTower ℂ T₂.idealSheaf.subscheme.functionField
        T₁.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hek.symm
    haveI : IsScalarTower T₂.idealSheaf.subscheme.functionField
        T₁.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField :=
      IsScalarTower.of_algebraMap_eq fun c => (congrArg (fun r => r c) hcompfg).symm
    refine MMP.Mori.topFormsMap_injective_of_bijective
      (K := T₁.idealSheaf.subscheme.functionField) (L := R.idealSheaf.subscheme.functionField)
      hbf n ?_
    rw [← hρT, MMP.Threefold.Mori.Helpers.topFormsMap_comp]

end MMP.BCHM.RationalMap.IsSmallBirationalMapOver
