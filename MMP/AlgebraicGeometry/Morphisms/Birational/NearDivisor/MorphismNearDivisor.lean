module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.PullbackDifferenceImage
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.ResolutionFibrePoint
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.DefinedWhereFibresContracted
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.MorphismNearDivisorImage
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.ResidueTransport
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.EqualDifferentsRestrictions
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SmoothCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Singularities.FunctionFieldIdentification
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Toric.ULiftLattice
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy

/-!
# Small birational maps as morphisms near a prime divisor

Let `U` be a normal projective variety over `ℂ`,
`π_k : Y_k ⟶ U` (`k = 1, 2`) projective morphisms from `ℚ`-factorial normal varieties and
`χ : Y₁ ⤏ Y₂` a small birational map over `U`. Let `T₁` be a normal prime divisor of `Y₁` whose
transform `T₂ = χ_* T₁` is a normal prime divisor, and suppose that the induced map
`σ = χ_{T₁} : T₁ ⤏ T₂` is an isomorphism. Let `Γ₂` be an `ℝ`-divisor on `Y₂` with
`coeff_{T₂} Γ₂ = 1` and `K_{Y₂} + Γ₂` ample over `U`, and put `Γ₁ = (χ⁻¹)_* Γ₂`. If
`σ^* Diff_{T₂}(Γ₂ - T₂) = Diff_{T₁}(Γ₁ - T₁)`, then `χ` is defined on an open subset `O ⊇ T₁`
of `Y₁`, and its restriction `h : O ⟶ Y₂` satisfies `h(T₁) = T₂`.

## Main results

* `BCHM.RationalMap.IsSmallBirationalMapOver.exists_image_support_eq_of_isIso_inducedMap`:
  `χ` is defined on an open `O ⊇ T₁`, and its restriction to `O` maps `T₁` onto `T₂`.

## Implementation notes

The prime divisors `T_k` are schemes through their reduced structures `T_k.idealSheaf.subscheme`,
and `T₂ = χ_* T₁` is `Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂`. That the induced map
`BCHM.RationalMap.inducedMap` is an isomorphism means that it is represented by an isomorphism
`e : T₁ ≅ T₂` of schemes. The pull-back `σ^* Θ` of an `ℝ`-divisor along this isomorphism is the
transform `(σ⁻¹)_* Θ` by the inverse of `e`. The inverse `χ⁻¹` is a rational map `ψ` with
`Mori.RationalMap.IsInverse χ ψ`.

The canonical divisor `K₂` of `Y₂` is explicit, of dimension `n + 1`; the differents are taken with
forms of degree `n + 1` on `Y_k` and `n` on `T_k`. The differents are predicates
(`Mori.RDivisor.IsFormIndependentDifferent`), so their compatibility under `σ` is stated with
divisors `Θ_k` satisfying them together with `σ^* Θ₂ = Θ₁`. Being defined on `O` with restriction
`h` is the existence of a representative of `χ` whose domain contains `O` and which restricts to
`h` on `O`, as in `Mori.RationalMap.IsIsoNear`.

As in [BCHM], the varieties are over `ℂ`, where resolution of singularities provides a smooth
common resolution of `χ` along `T₁`
(`BCHM.RationalMap.exists_isCommonResolution_comp_inducedMap_eq`). The separatedness of `Y₂`, a
consequence of its projectivity over the projective variety `U`, is an instance argument, needed to
form `BCHM.RationalMap.inducedMap`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsSmallBirationalMapOver

open MMP.Mori

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- A map over `U` is a map over the base field when the structure morphisms factor through `U`. -/
private theorem isOver_comp_aux {X Y U S : Scheme.{0}} [IsIntegral X] {χ : X.RationalMap Y}
    {π₁ : X ⟶ U} {π₂ : Y ⟶ U} (hχ : Flips.RationalMap.IsOver π₁ π₂ χ) (sU : U ⟶ S) :
    Flips.RationalMap.IsOver (π₁ ≫ sU) (π₂ ≫ sU) χ := by
  unfold Flips.RationalMap.IsOver at hχ ⊢
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  have h := congrArg Scheme.RationalMap.fromFunctionField hχ
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h ⊢
  rw [← Category.assoc, h, Category.assoc]

/-- **The push-forward of the divisor of a form along the inverse of a small map.** Let
`χ : Y₁ ⤏ Y₂` be a small birational map over `U` of normal varieties over `ℂ` with inverse `ψ`,
let `θ : ℂ(Y₂) → ℂ(Y₁)` be the `ℂ`-linear identification of function fields inducing `χ`, and let
`ω` be a rational form on `Y₂`, regarded as a form on `Y₁` through `θ`. Then `ψ_* div_{Y₂}(ω)` is
the divisor of this form on `Y₁`. -/
private theorem transformDivisor_inverse_formDivisor
    {U Y₁ Y₂ : Scheme.{0}} {s₁ : Y₁ ⟶ Spec (.of ℂ)} {s₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [CompactSpace Y₁] [LocallyOfFiniteType s₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [CompactSpace Y₂] [LocallyOfFiniteType s₂]
    (hY₁ : IsNormalVariety ℂ s₁) (hY₂ : IsNormalVariety ℂ s₂)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    (θ : Y₂.functionField →+* Y₁.functionField) (hθb : Function.Bijective θ)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y₂.fromSpecStalk (genericPoint Y₂) =
      χ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra s₁; letI := functionFieldAlgebra s₂
      θ.comp (algebraMap ℂ Y₂.functionField) = algebraMap ℂ Y₁.functionField)
    {n : ℕ} (ω : RationalTopForms s₂ n) :
    Mori.RationalMap.transformDivisor ψ (formDivisor s₂ ω) =
      formDivisor s₁ (letI := functionFieldAlgebra s₁; letI := functionFieldAlgebra s₂
        letI := θ.toAlgebra
        haveI : IsScalarTower ℂ Y₂.functionField Y₁.functionField := .of_algebraMap_eq' hθk.symm
        topFormsMap ℂ Y₂.functionField Y₁.functionField n ω) := by
  classical
  have hχc := hχ.isBirationalContractionOver
  have hψc : BCHM.RationalMap.IsBirationalContractionOver π₂ π₁ ψ := by
    obtain ⟨ψ₀, hψ₀, hψc₀⟩ := hχ.exists_isInverse
    have := (MMP.Positivity.IsBirational.existsUnique_isInverse hχc.isBirational).unique hψ₀ hψ
    subst this
    exact hψc₀
  let e := RingEquiv.ofBijective θ hθb
  let θψ : Y₁.functionField →+* Y₂.functionField := e.symm.toRingHom
  have hθψθ : ∀ x, θψ (θ x) = x := fun x => e.symm_apply_apply x
  have hθθψ : ∀ x, θ (θψ x) = x := fun x => e.apply_symm_apply x
  have h1 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
    hψ θ hθ
  have hθψ : Spec.map (CommRingCat.ofHom θψ) ≫ Y₁.fromSpecStalk (genericPoint Y₁) =
      ψ.fromFunctionField := by
    rw [← h1, ← Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom θ ≫ CommRingCat.ofHom θψ = 𝟙 _ := by
      ext x
      exact hθψθ x
    rw [this, Spec.map_id, Category.id_comp]
  letI := functionFieldAlgebra s₁
  letI := functionFieldAlgebra s₂
  have hθψk : θψ.comp (algebraMap ℂ Y₁.functionField) = algebraMap ℂ Y₂.functionField := by
    refine RingHom.ext fun c => ?_
    have := RingHom.congr_fun hθk c
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this]
    exact hθψθ _
  letI : Algebra Y₂.functionField Y₁.functionField := θ.toAlgebra
  letI : Algebra Y₁.functionField Y₂.functionField := θψ.toAlgebra
  haveI : IsScalarTower ℂ Y₂.functionField Y₁.functionField := .of_algebraMap_eq' hθk.symm
  haveI : IsScalarTower ℂ Y₁.functionField Y₂.functionField := .of_algebraMap_eq' hθψk.symm
  haveI : IsScalarTower Y₂.functionField Y₁.functionField Y₂.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => (hθψθ x).symm
  refine BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_formDivisor hY₂ hY₁ hψc
    θψ hθψ hθψk ω _ ?_
  have hcomp := MMP.Threefold.Mori.Helpers.topFormsMap_comp (k := ℂ) (A := Y₂.functionField)
    (B := Y₁.functionField) (C := Y₂.functionField) (d := n) ω
  have hid := MMP.Mori.topFormsMap_eq_self (k := ℂ) (RingHom.id Y₂.functionField)
    (fun _ => rfl) (d := n)
  rw [hcomp]
  exact hid ω

/-- **A small map is defined near a divisor on which it induces an isomorphism.** Let
`π_k : Y_k ⟶ U` be projective morphisms from `ℚ`-factorial normal varieties to a normal
projective variety over `ℂ`, `χ : Y₁ ⤏ Y₂` a small birational map over `U` with inverse `ψ`, and
`T₁` a normal prime divisor of `Y₁` with normal transform `T₂ = χ_* T₁`, such that the induced
map `σ : T₁ ⤏ T₂` is an isomorphism `e`.
Let `Γ₂` be an `ℝ`-divisor on `Y₂` with `coeff_{T₂} Γ₂ = 1` and `K₂ + Γ₂` ample over `U`. If
`Θ₂ = Diff_{T₂}(Γ₂ - T₂)`, `Θ₁ = Diff_{T₁}(ψ_* Γ₂ - T₁)` and `σ^* Θ₂ = Θ₁`, then `χ` is defined
on an open `O ⊇ T₁`, and its restriction `h : O ⟶ Y₂` satisfies `h(T₁) = T₂`. -/
@[mmp "lem_bsl_morphism_near_divisor"]
public theorem exists_image_support_eq_of_isIso_inducedMap
    {U Y₁ Y₂ : Scheme.{0}}
    {sU : U ⟶ Spec (.of ℂ)} {s₁ : Y₁ ⟶ Spec (.of ℂ)} {s₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType s₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType s₂] [Y₂.IsSeparated]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hs₁ : π₁ ≫ sU = s₁) (hs₂ : π₂ ≫ sU = s₂)
    (hY₁ : Fourfold.IsQFactorial s₁) (hY₂ : Fourfold.IsQFactorial s₂)
    {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂)
    [IsNormal T₁.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : e.hom.toRationalMap = inducedMap χ hT)
    {n : ℕ} {K₂ : Divisor Y₂} (hK₂ : K₂.IsCanonicalDivisor s₂ (n + 1))
    {Γ₂ : RDivisor Y₂} (hΓ₂ : Γ₂.coeff T₂ = 1)
    (hamp : Flips.IsRelativelyAmple π₂ (Divisor.toRDivisor K₂ + Γ₂))
    {Θ₁ : RDivisor T₁.idealSheaf.subscheme} {Θ₂ : RDivisor T₂.idealSheaf.subscheme}
    (hΘ₂ : haveI := T₂.integral
      haveI := LocallyOfFiniteType.isLocallyNoetherian (T₂.idealSheaf.subschemeι ≫ s₂)
      haveI := T₂.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      RDivisor.IsFormIndependentDifferent s₂ T₂.idealSheaf.subschemeι T₂ n
        (Γ₂ - Finsupp.single T₂ 1) Θ₂)
    (hΘ₁ : haveI := T₁.integral
      haveI := LocallyOfFiniteType.isLocallyNoetherian (T₁.idealSheaf.subschemeι ≫ s₁)
      haveI := T₁.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      RDivisor.IsFormIndependentDifferent s₁ T₁.idealSheaf.subschemeι T₁ n
        (Mori.RationalMap.transformDivisor ψ Γ₂ - Finsupp.single T₁ 1) Θ₁)
    (hΘ : Mori.RationalMap.transformDivisor e.inv.toRationalMap Θ₂ = Θ₁) :
    ∃ (O : Y₁.Opens) (h : O.toScheme ⟶ Y₂), (T₁.support : Set Y₁) ⊆ O ∧
      (∃ g : Y₁.PartialMap Y₂, g.toRationalMap = χ ∧
        ∃ hO : O ≤ g.domain, Y₁.homOfLE hO ≫ g.hom = h) ∧
      h '' (O.ι ⁻¹' (T₁.support : Set Y₁)) = (T₂.support : Set Y₂) := by
  classical
  haveI : IsIntegral T₁.idealSheaf.subscheme := T₁.integral
  haveI : IsIntegral T₂.idealSheaf.subscheme := T₂.integral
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
  have hdim₂ : topologicalKrullDim Y₂ = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    hK₂.topologicalKrullDim_eq
  have hdim₂' : topologicalKrullDim Y₂ = n + 1 := by rw [hdim₂]; push_cast; rfl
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
  haveI : QuasiCompact (p ≫ s₁) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ s₁)
  have hdim₁ : topologicalKrullDim Y₁ = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      s₁ p hpbir.functionFieldMap_bijective).symm.trans
      ((MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
        s₂ q hqbir.functionFieldMap_bijective).trans hdim₂)
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  obtain ⟨θ, hθb, hθ⟩ := exists_bijective_ringHom_of_specMap_eq
    χ.fromFunctionField p q hpbir.functionFieldMap_bijective hqbir.functionFieldMap_bijective
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      χ p q h₀ hinv hcomp)
  obtain ⟨hθk, hek, ω, ρ₁, ρ₂, hω0, hρ₁0, hρ₂0, hres₂, hres₁, hρ⟩ :=
    exists_isTopFormResidue_of_isIso_inducedMap hUn hUp hπ₁ hπ₂ hs₁ hs₂ hdim₂' hχ θ hθ hT e he
  haveI : T₂.idealSheaf.subscheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from T₂.idealSheaf.subschemeι]; infer_instance⟩
  have e1 : Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
      (inducedMap χ hT).fromFunctionField =
      R.idealSheaf.subscheme.fromSpecStalk (genericPoint R.idealSheaf.subscheme) ≫ g := by
    have := congrArg Scheme.RationalMap.fromFunctionField hind
    rwa [Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at this
  have hgf : g = f ≫ e.hom := by
    have h2 := e1
    rw [← he, Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom',
      ← Category.assoc, functionFieldMap_fromSpecStalk f] at h2
    haveI := Helpers_lem_voc_sections_non_positive.isDominant_fromSpecStalk_genericPoint'
      R.idealSheaf.subscheme
    refine (ext_of_isDominant (R.idealSheaf.subscheme.fromSpecStalk
      (genericPoint R.idealSheaf.subscheme)) ?_).symm
    rw [← Category.assoc]
    exact h2
  have hekS : e.hom ≫ T₂.idealSheaf.subschemeι ≫ s₂ = T₁.idealSheaf.subschemeι ≫ s₁ := by
    refine ext_of_isDominant f ?_
    calc f ≫ e.hom ≫ T₂.idealSheaf.subschemeι ≫ s₂
        = (f ≫ e.hom) ≫ T₂.idealSheaf.subschemeι ≫ s₂ := by rw [Category.assoc]
      _ = g ≫ T₂.idealSheaf.subschemeι ≫ s₂ := by rw [← hgf]
      _ = (g ≫ T₂.idealSheaf.subschemeι) ≫ s₂ := (Category.assoc _ _ _).symm
      _ = (R.idealSheaf.subschemeι ≫ q) ≫ s₂ := by rw [hcg]
      _ = R.idealSheaf.subschemeι ≫ p ≫ s₁ := by rw [Category.assoc, hpq.comp_eq_comp]
      _ = (R.idealSheaf.subschemeι ≫ p) ≫ s₁ := (Category.assoc _ _ _).symm
      _ = (f ≫ T₁.idealSheaf.subschemeι) ≫ s₁ := by rw [hcf]
      _ = f ≫ T₁.idealSheaf.subschemeι ≫ s₁ := Category.assoc _ _ _
  haveI : IsLocallyNoetherian T₁.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T₁.idealSheaf.subschemeι ≫ s₁)
  haveI : IsLocallyNoetherian T₂.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T₂.idealSheaf.subschemeι ≫ s₂)
  haveI : CompactSpace T₁.idealSheaf.subscheme :=
    T₁.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : CompactSpace T₂.idealSheaf.subscheme :=
    T₂.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  obtain ⟨G₁, G₂, hG₁, hG₂, hG⟩ := exists_isRestriction_eq_transformDivisor hUn hUp hπ₁ hπ₂ hs₁ hs₂
    hY₁ hY₂ hdim₁ hdim₂ hχ hψ hT e he hekS hΓ₂ hΘ₂ hΘ₁ hΘ θ hθ hθk rfl hω0 hρ₁0 hρ₂0 hres₂ hres₁ hρ
  have hA := transformDivisor_inverse_formDivisor hX hY hχ hψ θ hθb hθ hθk ω
  obtain ⟨D₂, hD₂def⟩ : ∃ D₂ : RDivisor Y₂, D₂ = Divisor.toRDivisor (formDivisor s₂ ω) + Γ₂ :=
    ⟨_, rfl⟩
  have hG₁' : RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
      (Mori.RationalMap.transformDivisor ψ D₂) G₁ := by
    rw [hD₂def, map_add, transformDivisor_toRDivisor_aux, hA]
    exact hG₁
  have hG₂' : RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂ D₂ G₂ := by
    rw [hD₂def]; exact hG₂
  have hYp₁ : Mori.IsProjectiveVariety ℂ s₁ := IsProjectiveVariety.of_isProjective hUp hπ₁ hs₁
  have hYp₂ : Mori.IsProjectiveVariety ℂ s₂ := IsProjectiveVariety.of_isProjective hUp hπ₂ hs₂
  have hτ0 : ω.toPluriForms s₂ ≠ 0 := RationalTopForms.toPluriForms_ne_zero hω0
  obtain ⟨φ, hφ⟩ := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₂ (m := 1) hτ0
  have hlin : RDivisor.RLinearlyEquivalentOver π₂ D₂ (Divisor.toRDivisor K₂ + Γ₂) := by
    refine ⟨1, 0, fun _ => 1, fun _ => φ, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
    have h1 : Divisor.toRDivisor (formDivisor s₂ ω) - Divisor.toRDivisor K₂ =
        Divisor.toRDivisor (principalDivisor φ) := by
      rw [← map_sub]
      congr 1
      rw [one_zsmul] at hφ
      exact hφ
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    rw [← h1, hD₂def]
    abel
  have hampD₂ : Flips.IsRelativelyAmple π₂ D₂ :=
    Flips.IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hYp₂ hUp hs₂ hamp
      (RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver hlin)
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsNormal U := hUn.2
  haveI : QuasiCompact s₂ := hY.1.toQuasiCompact
  have hnef : Flips.IsRelativelyNef ℂ s₂ π₂ D₂ := hampD₂.isRelativelyNef s₂
  have hD₂c : Flips.IsCartierCombination D₂ := hY₂.isCartierCombination D₂
  have hD₁c : Flips.IsCartierCombination (Mori.RationalMap.transformDivisor ψ D₂) :=
    hY₁.isCartierCombination _
  obtain ⟨pD₁, hpD₁, -⟩ := MMP.Flips.existsUnique_isRCartierPullback p hD₁c
  obtain ⟨qD₂, hqD₂, -⟩ := MMP.Flips.existsUnique_isRCartierPullback q hD₂c
  have hfg : (f ≫ e.hom).toRationalMap = g.toRationalMap := by rw [hgf]
  have hdisj := disjoint_image_supp_of_isIso_inducedMap hUn hUp hX hY hπ₁ hπ₂ hs₁ hs₂ hχ hψ hT e he
    hpq ((isSmoothScheme_iff _).mp hsmW) hR1 hR2 ((isSmoothScheme_iff _).mp hsmR) hcf hcg hfg
    hnef hG₁' hG₂' hG hpD₁ hqD₂
  have hZc : IsClosed (p.base '' ((pD₁ - qD₂).supp : Set W)) :=
    p.isClosedMap _ (pD₁ - qD₂).isClosed_supp
  let O : Y₁.Opens := ⟨(p.base '' ((pD₁ - qD₂).supp : Set W))ᶜ, hZc.isOpen_compl⟩
  have hTO : (T₁.support : Set Y₁) ⊆ O := fun x hx hxZ => Set.disjoint_left.1 hdisj hxZ hx
  have hχU : Flips.RationalMap.IsOver π₁ π₂ χ := hχ.isBirationalContractionOver.isOver
  have hfibre : ∀ x : Y₁, IsClosed ({x} : Set Y₁) → x ∈ O → ∃ y : Y₂, q '' (p ⁻¹' {x}) = {y} :=
    fun x hx hxO => IsCommonResolution.exists_image_preimage_singleton_eq_singleton hUn hUp hX hY
      hπ₁ hπ₂ hs₁ hs₂ hχU hpq hsmW hampD₂ hpD₁ hqD₂ hx hxO
  haveI : Mori.IsProperVariety ℂ s₁ := inferInstance
  haveI : Mori.IsProperVariety ℂ s₂ := inferInstance
  have hle : O ≤ RationalMap.dom χ :=
    IsCommonResolution.le_dom_of_image_preimage_eq_singleton hX inferInstance hpq O hfibre
  haveI : IsReduced Y₁ := inferInstance
  let g₀ : Y₁.PartialMap Y₂ := Scheme.RationalMap.toPartialMap χ
  have hg₀ : g₀.toRationalMap = χ := Scheme.RationalMap.toRationalMap_toPartialMap χ
  have hO₀ : O ≤ g₀.domain := hle
  have hrep : ∃ g : Y₁.PartialMap Y₂, g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Y₁.homOfLE hO ≫ g.hom = Y₁.homOfLE hO₀ ≫ g₀.hom :=
    ⟨g₀, hg₀, hO₀, rfl⟩
  have hχs : Flips.RationalMap.IsOver s₁ s₂ χ := by
    rw [← hs₁, ← hs₂]; exact isOver_comp_aux hχU sU
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hT
  obtain ⟨g', hg'P, hg'⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hT g' hg' hg'P
  exact ⟨O, Y₁.homOfLE hO₀ ≫ g₀.hom, hTO, hrep,
    MMP.BCHM.RationalMap.image_support_eq_of_apply_genericPoint_eq inferInstance hY.1 hχs
      ⟨g', hg', hg'P, hη.symm⟩ hTO hrep⟩

end MMP.BCHM.RationalMap.IsSmallBirationalMapOver
