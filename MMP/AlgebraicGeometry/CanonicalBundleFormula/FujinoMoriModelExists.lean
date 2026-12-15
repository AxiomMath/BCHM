module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriKltTrivial
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.EquidimensionalSmoothModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationVariety
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationDominant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite
public import MMP.AlgebraicGeometry.Morphisms.HProjective
public import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Existence of Fujino–Mori models

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k` of
characteristic zero, `K_X = div_X(Ω)` for a nonzero rational top form `Ω`, `Δ` a `ℚ`-divisor with
`(X, Δ)` klt, `b ≥ 1` an integer with `bΔ` integral, and `φ` a rational function on `X` with
`V(f, ib(K_X + Δ)) = k(Y) φ^i` for every integer `i ≥ 1`. Then `(f, Ω, Δ, b, φ)` has a
Fujino–Mori model `(C', σ, X', ν, f')` (`Flips.IsFujinoMoriModel`).

The base `C'` is a smooth model of `Y` over which every prime divisor of the induced fibration
`f' : X' ⟶ C'` is mapped onto `C'` or onto a prime divisor, and `X'` is the normalization of the
main component of `X ×_Y C'`; the fibration `f : (X, Δ - (1/b) G) → Y`, `G = div(φ) + b(K_X + Δ)`,
is klt-trivial with data `(b, φ, 0)`, and so is the induced fibration on `X'`.

## Main results

* `Flips.exists_isFujinoMoriModel`: a Fujino–Mori model of `(f, Ω, Δ, b, φ)` exists.

## Implementation notes

* Fujino and Mori [FujinoMori2000] work over `ℂ`; here `k` is any field of characteristic zero,
  where resolutions of singularities exist. Effectivity of `Δ` and normality of `X` are part of
  `(X, Δ)` being klt (`Flips.IsKawamataLogTerminal`: `Δ` is a boundary), and integrality of `bΔ`
  is stated coefficientwise.
* The rational function `φ` is a unit of the ring of rational functions `K(X)`; the hypothesis on
  the horizontal sections is stated for its image in the function field `k(X)` under
  `Mori.rationalFunctionsEquivFunctionField`, and the multiple `ib(K_X + Δ)` is
  `i • (b • (K_X + Δ))`, as in `Flips.IsFujinoMoriModel`. The membership `φ ∈ V(f, b(K_X + Δ))`
  is the case `i = 1` and is not assumed separately.
* The derived data `Θ'`, `φ'` and `G'` of the model are part of the conclusion; they are pinned
  down by `Flips.IsFujinoMoriModel`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], 4.4
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori CategoryTheory.Limits

/-- The closed subscheme `Z` of `X ×_Y Y'` of the fibration induced by `α : Y' ⟶ Y`: the closure,
with its reduced structure, of the image of `X ×_Y Spec k(Y') → X ×_Y Y'`. -/
private noncomputable abbrev inducedClosure {X Y Y' : Scheme.{u}} [IsIntegral Y'] (f : X ⟶ Y)
    (α : Y' ⟶ Y) : (pullback f α).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range (pullback.map f
    (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X) (Y'.fromSpecStalk (genericPoint Y'))
    (𝟙 Y) (by simp) (by simp))), isClosed_closure⟩

/-- The normalization `X'` of the closure `Z` of the generic fibre of `X ×_Y C'`. -/
private noncomputable abbrev indNorm {X Y C' : Scheme.{u}} [IsIntegral C'] (f : X ⟶ Y)
    (σ : C' ⟶ Y) [IsIntegral (inducedClosure f σ).subscheme] : Scheme.{u} :=
  ((inducedClosure f σ).subscheme.fromSpecStalk
    (genericPoint (inducedClosure f σ).subscheme)).normalization

/-- The normalization morphism `X' ⟶ Z`. -/
private noncomputable abbrev indJ {X Y C' : Scheme.{u}} [IsIntegral C'] (f : X ⟶ Y)
    (σ : C' ⟶ Y) [IsIntegral (inducedClosure f σ).subscheme] :
    indNorm f σ ⟶ (inducedClosure f σ).subscheme :=
  ((inducedClosure f σ).subscheme.fromSpecStalk
    (genericPoint (inducedClosure f σ).subscheme)).fromNormalization

/-- The source map `ν_X : X' ⟶ X` of the induced fibration. -/
private noncomputable abbrev indν {X Y C' : Scheme.{u}} [IsIntegral C'] (f : X ⟶ Y)
    (σ : C' ⟶ Y) [IsIntegral (inducedClosure f σ).subscheme] : indNorm f σ ⟶ X :=
  indJ f σ ≫ (inducedClosure f σ).subschemeι ≫ pullback.fst f σ

/-- The map `f' : X' ⟶ C'` of the induced fibration. -/
private noncomputable abbrev indf {X Y C' : Scheme.{u}} [IsIntegral C'] (f : X ⟶ Y)
    (σ : C' ⟶ Y) [IsIntegral (inducedClosure f σ).subscheme] : indNorm f σ ⟶ C' :=
  indJ f σ ≫ (inducedClosure f σ).subschemeι ≫ pullback.snd f σ

private theorem isIntegral_inducedClosure {k : Type u} [Field k] [CharZero k] {X Y C' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sC : C' ⟶ Spec (.of k)} {f : X ⟶ Y}
    [IsNormal X] (hf : IsContraction k sY sX f) [IsIntegral C'] (hC : Mori.IsVariety k sC)
    (σ : C' ⟶ Y) [IsDominant σ] :
    Mori.IsVariety k ((inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC) :=
  IsContraction.isVariety_subscheme_vanishingIdeal_closure_range hf hC σ

/-- The normalization of the closure `Z` of the generic fibre of `X ×_Y C'` is a normal integral
scheme, finite over `Z`, dominating `X`. -/
private theorem indNorm_facts {k : Type u} [Field k] {X Y C' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sC : C' ⟶ Spec (.of k)} {f : X ⟶ Y}
    (hf : IsContraction k sY sX f) [IsIntegral C']
    (σ : C' ⟶ Y) [IsDominant σ] (hσs : σ ≫ sY = sC) [IsIntegral X] [IsDominant f]
    [hZi : IsIntegral (inducedClosure f σ).subscheme]
    (hZv : Mori.IsVariety k ((inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC)) :
    IsIntegral (indNorm f σ) ∧ IsLocallyNoetherian (indNorm f σ) ∧ IsNormal (indNorm f σ) ∧
      CompactSpace (indNorm f σ) ∧ IsDominant (indν f σ) ∧
      LocallyOfFiniteType (indν f σ ≫ sX) ∧ IsFinite (indJ f σ) := by
  set Zs := (inducedClosure f σ).subscheme with hZs
  letI : Zs.Over (Spec (.of k)) := ⟨(inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC⟩
  haveI : MMP.Intersection.IsIntegralAlgebraicScheme k Zs :=
    { locallyOfFiniteType := hZv.toLocallyOfFiniteType
      quasiCompact := hZv.toQuasiCompact }
  obtain ⟨⟨hXn, hXnv⟩, hfin, hbir⟩ :=
    MMP.Intersection.Scheme.isNormalVariety_integralNormalization_and_isFinite_and_isBirational
      k Zs
  letI : (MMP.Intersection.Scheme.integralNormalization Zs).Over (Spec (.of k)) :=
      ⟨MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k)⟩
  haveI hi : IsIntegral (MMP.Intersection.Scheme.integralNormalization Zs) := hXn.toIsIntegral
  haveI hl : LocallyOfFiniteType
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k)) :=
    hXn.locallyOfFiniteType
  haveI hq : QuasiCompact
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k)) :=
    hXn.quasiCompact
  have hZfin := MMP.finite_irreducibleComponents_of_isIntegral Zs
  haveI hn : IsNormal (MMP.Intersection.Scheme.integralNormalization Zs) :=
    isNormal_normalization_of_isField (Field.toIsField _) _
  haveI hln : IsLocallyNoetherian (MMP.Intersection.Scheme.integralNormalization Zs) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k))
  haveI hc : CompactSpace (MMP.Intersection.Scheme.integralNormalization Zs) :=
    QuasiCompact.compactSpace_of_compactSpace
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k))
  haveI hj : IsDominant (MMP.Intersection.Scheme.fromIntegralNormalization Zs) :=
    IsBirational.isDominant hbir
  haveI : IsDominant ((inducedClosure f σ).subschemeι ≫ pullback.fst f σ) :=
    isDominant_subschemeι_comp_pullback_fst f σ
  have hcomm : (inducedClosure f σ).subschemeι ≫ pullback.fst f σ ≫ sX =
      (inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC := by
    rw [← hf.comp_eq, ← hσs, ← Category.assoc (pullback.fst f σ) f sY, pullback.condition,
      Category.assoc]
  have hdom : IsDominant (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫
      (inducedClosure f σ).subschemeι ≫ pullback.fst f σ) := inferInstance
  refine ⟨hi, hln, hn, hc, hdom, ?_, hfin⟩
  have : (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ (inducedClosure f σ).subschemeι ≫
      pullback.fst f σ) ≫ sX =
      MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of k) := by
    rw [Category.assoc, Category.assoc, hcomm]; rfl
  exact this ▸ hl

/-- The open `X ×_Y σ⁻¹(U)` of `X ×_Y C'`. -/
private noncomputable abbrev pbOpen {X Y C' : Scheme.{u}} (f : X ⟶ Y) (σ : C' ⟶ Y)
    (U : Y.Opens) : (pullback f σ).Opens :=
  pullback.snd f σ ⁻¹ᵁ σ ⁻¹ᵁ U

private lemma isOpenImmersion_pbOpen_fst {X Y C' : Scheme.{u}} (f : X ⟶ Y) (σ : C' ⟶ Y)
    (U : Y.Opens) [IsIso (σ ∣_ U)] :
    IsOpenImmersion ((pbOpen f σ U).ι ≫ pullback.fst f σ) := by
  have hsq := (isPullback_morphismRestrict (pullback.snd f σ) (σ ⁻¹ᵁ U)).paste_vert
    (IsPullback.of_hasPullback f σ).flip
  have : IsOpenImmersion ((σ ⁻¹ᵁ U).ι ≫ σ) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq this

private lemma range_pbOpen_fst {X Y C' : Scheme.{u}} (f : X ⟶ Y) (σ : C' ⟶ Y)
    (U : Y.Opens) [IsIso (σ ∣_ U)] :
    Set.range ((pbOpen f σ U).ι ≫ pullback.fst f σ) = ((f ⁻¹ᵁ U : X.Opens) : Set X) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have h1 : f (pullback.fst f σ p.1) = σ (pullback.snd f σ p.1) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    show f (pullback.fst f σ p.1) ∈ U
    rw [h1]
    exact p.2
  · intro hx
    obtain ⟨y₁, hy₁, hσy⟩ := σ.exists_mem_preimage_eq_of_isIso_morphismRestrict U (y := f x) hx
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := σ) x y₁
      hσy.symm
    refine ⟨⟨z, ?_⟩, hz1⟩
    show σ (pullback.snd f σ z) ∈ U
    rw [hz2, hσy]
    exact hx

private lemma eq_of_apply_eq_of_isIso_restrict {Y C' : Scheme.{u}} (σ : C' ⟶ Y) (U : Y.Opens)
    [IsIso (σ ∣_ U)] {a b : C'} (ha : σ a ∈ U) (hb : σ b ∈ U) (h : σ a = σ b) : a = b := by
  have e1 := morphismRestrict_base_coe σ U ⟨a, ha⟩
  have e2 := morphismRestrict_base_coe σ U ⟨b, hb⟩
  have h1 := (Scheme.homeoOfIso (asIso (σ ∣_ U))).injective
    (a₁ := (⟨a, ha⟩ : ↥(σ ⁻¹ᵁ U))) (a₂ := ⟨b, hb⟩) (Subtype.ext (e1.trans (h.trans e2.symm)))
  exact congrArg Subtype.val h1

private lemma pbOpen_subset_range_ι {X Y C' : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral C'] (f : X ⟶ Y) [IsDominant f] (σ : C' ⟶ Y) [IsDominant σ] (U : Y.Opens)
    [IsIso (σ ∣_ U)] (hU : genericPoint Y ∈ U) :
    ∀ p : ↥(pullback f σ), p ∈ pbOpen f σ U → p ∈ Set.range (inducedClosure f σ).subschemeι := by
  intro p hp
  haveI := isOpenImmersion_pbOpen_fst f σ U
  have hη : genericPoint X ∈ Set.range ((pbOpen f σ U).ι ≫ pullback.fst f σ) := by
    rw [range_pbOpen_fst]
    show f (genericPoint X) ∈ U
    rw [apply_genericPoint_eq_genericPoint f]; exact hU
  obtain ⟨q, hq⟩ := hη
  have hqη : pullback.fst f σ q.1 = genericPoint X := hq
  have hηC : σ (genericPoint C') ∈ U := by
    rw [apply_genericPoint_eq_genericPoint σ]; exact hU
  have hsnd : pullback.snd f σ q.1 = genericPoint C' := by
    refine eq_of_apply_eq_of_isIso_restrict σ U q.2 hηC ?_
    have h1 : f (pullback.fst f σ q.1) = σ (pullback.snd f σ q.1) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    rw [← h1, hqη, apply_genericPoint_eq_genericPoint f, apply_genericPoint_eq_genericPoint σ]
  have hqg : q.1 ∈ Set.range (pullback.map f (C'.fromSpecStalk (genericPoint C') ≫ σ) f σ
      (𝟙 X) (C'.fromSpecStalk (genericPoint C')) (𝟙 Y) (by simp) (by simp)) := by
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨pullback.fst f σ q.1, rfl⟩, ?_⟩
    show pullback.snd f σ q.1 ∈ Set.range (C'.fromSpecStalk (genericPoint C'))
    rw [hsnd]
    exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
  have hsp : q ⤳ (⟨p, hp⟩ : ↥(pbOpen f σ U : Set ↥(pullback f σ))) := by
    refine (((pbOpen f σ U).ι ≫ pullback.fst f σ).isOpenEmbedding.isInducing.specializes_iff).1 ?_
    rw [hq]
    exact (genericPoint_spec X).specializes (Set.mem_univ _)
  have hsp' : q.1 ⤳ p := by
    have := hsp.map (continuous_subtype_val)
    exact this
  show p ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal _).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact closure_mono (Set.singleton_subset_iff.2 hqg) (specializes_iff_mem_closure.1 hsp')

private lemma isIso_ι_restrict_pbOpen {X Y C' : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral C'] (f : X ⟶ Y) [IsDominant f] (σ : C' ⟶ Y) [IsDominant σ] (U : Y.Opens)
    [IsIso (σ ∣_ U)] (hU : genericPoint Y ∈ U) :
    IsIso ((inducedClosure f σ).subschemeι ∣_ pbOpen f σ U) := by
  haveI := isOpenImmersion_pbOpen_fst f σ U
  haveI : IsReduced (pbOpen f σ U).toScheme :=
    isReduced_of_isOpenImmersion ((pbOpen f σ U).ι ≫ pullback.fst f σ)
  haveI : Surjective ((inducedClosure f σ).subschemeι ∣_ pbOpen f σ U) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨z, hz⟩ := pbOpen_subset_range_ι f σ U hU p.1 p.2
    refine ⟨⟨z, ?_⟩, Subtype.ext ?_⟩
    · show (inducedClosure f σ).subschemeι z ∈ pbOpen f σ U
      rw [hz]; exact p.2
    · exact (morphismRestrict_base_coe _ _ _).trans hz
  exact isIso_of_isClosedImmersion_of_surjective _

/-- Relative normalization only depends on the source up to isomorphism. -/
private theorem exists_iso_normalization_aux {X X' Y : Scheme.{u}} (e : X ≅ X') (k : X' ⟶ Y)
    (k' : X ⟶ Y) (hk : k' = e.hom ≫ k) [QuasiCompact k] [QuasiSeparated k]
    [QuasiCompact k'] [QuasiSeparated k'] :
    ∃ ε : k'.normalization ≅ k.normalization,
      ε.hom ≫ k.fromNormalization = k'.fromNormalization := by
  have hk2 : k = e.inv ≫ k' := by rw [hk]; simp
  let a : k'.normalization ⟶ k.normalization :=
    k'.normalizationDesc (e.hom ≫ k.toNormalization) k.fromNormalization (by rw [hk]; simp)
  let b : k.normalization ⟶ k'.normalization :=
    k.normalizationDesc (e.inv ≫ k'.toNormalization) k'.fromNormalization (by rw [hk2]; simp)
  have ha : a ≫ k.fromNormalization = k'.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hb : b ≫ k'.fromNormalization = k.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hta : k'.toNormalization ≫ a = e.hom ≫ k.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have htb : k.toNormalization ≫ b = e.inv ≫ k'.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine Scheme.Hom.normalization.hom_ext k' _ _ k'.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, hta, Category.assoc, htb]; simp
    · rw [Category.assoc, hb, ha]
    · simp
  · refine Scheme.Hom.normalization.hom_ext k _ _ k.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htb, Category.assoc, hta]; simp
    · rw [Category.assoc, ha, hb]
    · simp

/-- The residue map at the generic point of an integral scheme is an isomorphism. -/
private theorem isIso_residue_genericPoint_aux (Z : Scheme.{u}) [IsIntegral Z] :
    IsIso (Z.residue (genericPoint Z)) := by
  have hbij : Function.Bijective (Z.residue (genericPoint Z)).hom := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk (genericPoint Z)) :=
      (IsLocalRing.residue_eq_zero_iff a).mp ha
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField _)] at this
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

/-- Universal property of the normalization of an integral scheme `Z`, the relative normalization
of `Spec K(Z) ⟶ Z`: a morphism from a normal scheme sending generic points to the generic point
lifts uniquely. -/
private theorem existsUnique_lift_integralNormalization' (Z : Scheme.{u}) [IsIntegral Z]
    {T : Scheme.{u}} [IsNormal T] (u : T ⟶ Z) (hu : ∀ t ∈ genericPoints T, u t = genericPoint Z) :
    ∃! s : T ⟶ (Z.fromSpecStalk (genericPoint Z)).normalization,
      s ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization = u := by
  have hZ := MMP.finite_irreducibleComponents_of_isIntegral Z
  have : IsIso (Z.residue (genericPoint Z)) := isIso_residue_genericPoint_aux Z
  let b : Spec (Z.residueField (genericPoint Z)) ≅ Spec (Z.presheaf.stalk (genericPoint Z)) :=
    asIso (Spec.map (Z.residue (genericPoint Z)))
  let c : Spec (Z.residueField (genericPoint Z)) ≅ Z.genericPointResidueSpectrum :=
    asIso (MMP.specFunctionFieldToGenericPointResidueSpectrum Z)
  let e0 : Spec (Z.presheaf.stalk (genericPoint Z)) ≅ Z.genericPointResidueSpectrum :=
    b.symm ≪≫ c
  have he0 : Z.fromSpecStalk (genericPoint Z) = e0.hom ≫ Z.fromGenericPointResidueFields := by
    simp only [e0, Iso.trans_hom, Iso.symm_hom, Category.assoc, c, asIso_hom,
      MMP.specFunctionFieldToGenericPointResidueSpectrum_comp]
    rw [Iso.eq_inv_comp]
    rfl
  haveI : QuasiCompact Z.fromGenericPointResidueFields := by
    have : Z.fromGenericPointResidueFields = e0.inv ≫ Z.fromSpecStalk (genericPoint Z) := by
      rw [he0]; simp
    rw [this]; infer_instance
  haveI : QuasiSeparated Z.fromGenericPointResidueFields := by
    have : Z.fromGenericPointResidueFields = e0.inv ≫ Z.fromSpecStalk (genericPoint Z) := by
      rw [he0]; simp
    rw [this]; infer_instance
  obtain ⟨ε, hε⟩ := exists_iso_normalization_aux e0 Z.fromGenericPointResidueFields
    (Z.fromSpecStalk (genericPoint Z)) he0
  obtain ⟨g, hg, huniq⟩ := Scheme.existsUnique_lift_normalization hZ u
    (fun η => by
      rw [hu η.1 η.2]
      rw [genericPoints_eq_singleton]; rfl)
  refine ⟨g ≫ ε.inv, ?_, ?_⟩
  · have : ε.inv ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization =
        Z.fromGenericPointResidueFields.fromNormalization := by
      rw [Iso.inv_comp_eq, hε]
    simp only [Category.assoc, this]
    exact hg
  · intro y hy
    have : y ≫ ε.hom = g := by
      refine huniq _ ?_
      show (y ≫ ε.hom) ≫ Scheme.Hom.fromNormalization Z.fromGenericPointResidueFields = u
      rw [Category.assoc, hε]; exact hy
    rw [← this]; simp

/-- The normalization of an integral scheme is an isomorphism over every normal open. -/
private lemma isIso_fromNormalization_restrict {Z : Scheme.{u}} [IsIntegral Z]
    [IsNormal (Z.fromSpecStalk (genericPoint Z)).normalization]
    (V : Z.Opens) [Nonempty V] [IsNormal V.toScheme] :
    IsIso ((Z.fromSpecStalk (genericPoint Z)).fromNormalization ∣_ V) := by
  set j := (Z.fromSpecStalk (genericPoint Z)).fromNormalization with hj
  haveI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have hgen : ∀ t ∈ genericPoints V.toScheme, V.ι t = genericPoint Z := by
    intro t ht
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ht
    subst ht
    exact genericPoint_eq_of_isOpenImmersion V.ι
  obtain ⟨s, hs, -⟩ := existsUnique_lift_integralNormalization' Z V.ι hgen
  have hsq := isPullback_morphismRestrict j V
  have hw : 𝟙 _ ≫ V.ι = s ≫ j := by rw [hs, Category.id_comp]
  let s' := hsq.lift (𝟙 _) s hw
  have h1 : s' ≫ (j ∣_ V) = 𝟙 _ := hsq.lift_fst _ _ _
  have h2 : s' ≫ (j ⁻¹ᵁ V).ι = s := hsq.lift_snd _ _ _
  refine ⟨⟨s', ?_, h1⟩⟩
  -- the points of `j⁻¹ V`
  haveI : IsNormal (j ⁻¹ᵁ V).toScheme := isNormal_of_isOpenImmersion (j ⁻¹ᵁ V).ι
  haveI : Nonempty (j ⁻¹ᵁ V) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨⟨s v, ?_⟩⟩
    show j (s v) ∈ V
    rw [← Scheme.Hom.comp_apply, hs]
    exact v.2
  haveI : IsIntegral (j ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (j ⁻¹ᵁ V).ι
  have hgenP : ∀ t ∈ genericPoints (j ⁻¹ᵁ V).toScheme,
      ((j ⁻¹ᵁ V).ι ≫ j) t = genericPoint Z := by
    intro t ht
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ht
    subst ht
    have h5 : j (s (genericPoint V.toScheme)) = genericPoint Z := by
      rw [← Scheme.Hom.comp_apply, hs]; exact hgen _ (by
        rw [genericPoints_eq_singleton]; rfl)
    have hv : j (s (genericPoint V.toScheme)) ∈ V := by
      rw [h5]
      exact (genericPoint_spec Z).mem_open_set_iff V.isOpen |>.2 (by
        obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨v.1, trivial, v.2⟩)
    have h3 : genericPoint (j ⁻¹ᵁ V).toScheme ⤳
        (⟨s (genericPoint V.toScheme), hv⟩ : (j ⁻¹ᵁ V).toScheme) :=
      genericPoint_specializes _
    have h4 := h3.map ((j ⁻¹ᵁ V).ι ≫ j).continuous
    have h6 : ((j ⁻¹ᵁ V).ι ≫ j) ⟨s (genericPoint V.toScheme), hv⟩ = genericPoint Z := h5
    rw [h6] at h4
    exact (h4.antisymm ((genericPoint_spec Z).specializes (Set.mem_univ _))).eq
  obtain ⟨s2, -, hu⟩ := existsUnique_lift_integralNormalization' Z ((j ⁻¹ᵁ V).ι ≫ j) hgenP
  have ha : ((j ∣_ V) ≫ s' ≫ (j ⁻¹ᵁ V).ι) ≫ j = (j ⁻¹ᵁ V).ι ≫ j := by
    rw [h2, Category.assoc, hs, hsq.w]
  have hb : (j ⁻¹ᵁ V).ι ≫ j = (j ⁻¹ᵁ V).ι ≫ j := rfl
  refine hsq.hom_ext ?_ ?_
  · rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.id_comp]
    exact (hu _ ha).trans (hu _ hb).symm

private lemma isIso_stalkMap_of_isOpenImmersion_comp {A B : Scheme.{u}} (W : A.Opens) (μ : A ⟶ B)
    [IsOpenImmersion (W.ι ≫ μ)] {x : A} (hx : x ∈ W) : IsIso (μ.stalkMap x) := by
  let x' : W.toScheme := ⟨x, hx⟩
  have h3 : IsIso ((W.ι ≫ μ).stalkMap x') := IsOpenImmersion.instIsIsoCommRingCatStalkMap _ x'
  rw [Scheme.Hom.stalkMap_comp] at h3
  have h5 : IsIso (W.ι.stalkMap x') := IsOpenImmersion.instIsIsoCommRingCatStalkMap _ x'
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (W.ι.stalkMap x') h5 h3

/-- **The source map of the induced fibration is a local isomorphism over the generic point of the
base.** -/
private lemma isIso_stalkMap_induced {X Y C' : Scheme.{u}} [IsIntegral X] [IsNormal X]
    [IsIntegral Y] [IsIntegral C'] (f : X ⟶ Y) [IsDominant f] (σ : C' ⟶ Y) [IsDominant σ]
    (U : Y.Opens) [IsIso (σ ∣_ U)] (hU : genericPoint Y ∈ U)
    [IsIntegral (inducedClosure f σ).subscheme]
    [IsNormal ((inducedClosure f σ).subscheme.fromSpecStalk
      (genericPoint (inducedClosure f σ).subscheme)).normalization]
    (x' : ((inducedClosure f σ).subscheme.fromSpecStalk
      (genericPoint (inducedClosure f σ).subscheme)).normalization)
    (hx' : (((inducedClosure f σ).subscheme.fromSpecStalk
      (genericPoint (inducedClosure f σ).subscheme)).fromNormalization ≫
        (inducedClosure f σ).subschemeι ≫ pullback.snd f σ) x' = genericPoint C') :
    IsIso ((((inducedClosure f σ).subscheme.fromSpecStalk
      (genericPoint (inducedClosure f σ).subscheme)).fromNormalization ≫
        (inducedClosure f σ).subschemeι ≫ pullback.fst f σ).stalkMap x') := by
  set j := ((inducedClosure f σ).subscheme.fromSpecStalk
      (genericPoint (inducedClosure f σ).subscheme)).fromNormalization with hj
  set ι := (inducedClosure f σ).subschemeι with hι
  haveI := isOpenImmersion_pbOpen_fst f σ U
  haveI := isIso_ι_restrict_pbOpen f σ U hU
  haveI : IsNormal (pbOpen f σ U).toScheme :=
    isNormal_of_isOpenImmersion ((pbOpen f σ U).ι ≫ pullback.fst f σ)
  have hp : ι (j x') ∈ pbOpen f σ U := by
    show σ (pullback.snd f σ (ι (j x'))) ∈ U
    have : pullback.snd f σ (ι (j x')) = genericPoint C' := hx'
    rw [this, apply_genericPoint_eq_genericPoint σ]; exact hU
  haveI : Nonempty (ι ⁻¹ᵁ pbOpen f σ U) := ⟨⟨j x', hp⟩⟩
  haveI : IsNormal (ι ⁻¹ᵁ pbOpen f σ U).toScheme :=
    isNormal_of_iso (asIso (ι ∣_ pbOpen f σ U))
  haveI := isIso_fromNormalization_restrict (ι ⁻¹ᵁ pbOpen f σ U)
  have h1 : IsIso (j.stalkMap x') :=
    j.isIso_stalkMap_of_mem_preimage (ι ⁻¹ᵁ pbOpen f σ U) (x := x') hp
  have h2 : IsIso (ι.stalkMap (j x')) :=
    ι.isIso_stalkMap_of_mem_preimage (pbOpen f σ U) (x := j x') hp
  have h3 : IsIso ((pullback.fst f σ).stalkMap (ι (j x'))) :=
    isIso_stalkMap_of_isOpenImmersion_comp (pbOpen f σ U) _ hp
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h3 h2) h1

private lemma coheight_eq_of_isIso_stalkMap {A B : Scheme.{u}} [IsLocallyNoetherian A]
    [IsLocallyNoetherian B] (μ : A ⟶ B) (a : A) [IsIso (μ.stalkMap a)] :
    Order.coheight a = Order.coheight (μ a) := by
  have h1 := ringKrullDim_stalk_eq_coheight a
  have h2 := ringKrullDim_stalk_eq_coheight (μ a)
  have h3 : ringKrullDim (B.presheaf.stalk (μ a)) = ringKrullDim (A.presheaf.stalk a) :=
    ringKrullDim_eq_of_ringEquiv (asIso (μ.stalkMap a)).commRingCatIsoToRingEquiv
  rw [h2, h1] at h3
  exact_mod_cast h3.symm

/-- Data saying that `ν : X' ⟶ X` is a local isomorphism along the generic point of the base: the
squares commute, `ν` is surjective, `σ` is injective over the generic point of `Y`, and the stalk
maps of `ν` at the points of `X'` over the generic point of `C'` are isomorphisms. -/
private structure LocalIso {X' X Y C' : Scheme.{u}} [IsIntegral Y] [IsIntegral C'] (ν : X' ⟶ X)
    (f : X ⟶ Y) (f' : X' ⟶ C') (σ : C' ⟶ Y) : Prop where
  comm : ν ≫ f = f' ≫ σ
  gen : σ (genericPoint C') = genericPoint Y
  stalk : ∀ x' : X', f' x' = genericPoint C' → IsIso (ν.stalkMap x')
  inj : ∀ c : C', σ c = genericPoint Y → c = genericPoint C'
  surj : Function.Surjective ν

section LocalIso

variable {X' X Y C' : Scheme.{u}} [IsIntegral Y] [IsIntegral C'] [IsLocallyNoetherian X']
  [IsLocallyNoetherian X] {ν : X' ⟶ X} {f : X ⟶ Y} {f' : X' ⟶ C'} {σ : C' ⟶ Y}

private lemma LocalIso.exists_primeDivisor_image (h : LocalIso ν f f' σ) (Q : Mori.PrimeDivisor X')
    (hQ : f' Q.genericPoint = genericPoint C') :
    ∃ P : Mori.PrimeDivisor X, P.genericPoint = ν Q.genericPoint ∧
      IsIso (ν.stalkMap Q.genericPoint) ∧ f P.genericPoint = genericPoint Y := by
  haveI := h.stalk _ hQ
  have h1 : Order.coheight (ν Q.genericPoint) = 1 := by
    rw [← coheight_eq_of_isIso_stalkMap ν Q.genericPoint, Q.coheight_genericPoint]
  have hg : Mori.PrimeDivisor.genericPoint
      (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (ν Q.genericPoint) h1) = ν Q.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1, hg, inferInstance, ?_⟩
  rw [hg, ← Scheme.Hom.comp_apply, h.comm, Scheme.Hom.comp_apply, hQ, h.gen]

private lemma LocalIso.exists_primeDivisor_preimage (h : LocalIso ν f f' σ)
    (P : Mori.PrimeDivisor X) (hP : f P.genericPoint = genericPoint Y) :
    ∃ Q : Mori.PrimeDivisor X', f' Q.genericPoint = genericPoint C' ∧
      ν Q.genericPoint = P.genericPoint ∧ IsIso (ν.stalkMap Q.genericPoint) := by
  obtain ⟨x', hx'⟩ := h.surj P.genericPoint
  have hf' : f' x' = genericPoint C' := by
    apply h.inj
    rw [← Scheme.Hom.comp_apply, ← h.comm, Scheme.Hom.comp_apply, hx', hP]
  haveI := h.stalk _ hf'
  have h1 : Order.coheight x' = 1 := by
    rw [coheight_eq_of_isIso_stalkMap ν x', hx', P.coheight_genericPoint]
  have hg : Mori.PrimeDivisor.genericPoint
      (AlgebraicGeometry.PrimeDivisor.ofCoheightOne x' h1) = x' :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x' h1
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne x' h1, ?_, ?_, ?_⟩
  · rw [hg]; exact hf'
  · rw [hg]; exact hx'
  · rw [hg]; infer_instance

end LocalIso

section Transfer

variable {X' X : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (μ : X' ⟶ X) [IsDominant μ]
  (Q : Mori.PrimeDivisor X') (P : Mori.PrimeDivisor X) (hQ : P.genericPoint = μ Q.genericPoint)
  [IsIso (μ.stalkMap Q.genericPoint)]

include hQ in
private lemma divisorialValuation_functionFieldMap_eq (g : X.functionField) :
    Q.divisorialValuation (functionFieldMap μ g) = P.divisorialValuation g := by
  by_cases hg : g = 0
  · simp [hg]
  have hg' : functionFieldMap μ g ≠ 0 := fun h =>
    hg ((functionFieldMap μ).injective (by rw [h, map_zero]))
  rw [Q.divisorialValuation_eq_exp_neg_ord hg', P.divisorialValuation_eq_exp_neg_ord hg,
    μ.ord_functionFieldMap_of_isIso_stalkMap Q P hQ g]

include hQ in
private lemma ord_unit_functionFieldMap_eq (φ : (RationalFunctions X)ˣ) :
    Q.ord (Units.map ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
      ((functionFieldMap μ).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
        φ) = P.ord φ := by
  rw [Q.ord_eq_ord_rationalFunctionsEquivFunctionField, P.ord_eq_ord_rationalFunctionsEquivFunctionField]
  have : rationalFunctionsEquivFunctionField X' (↑(Units.map
      ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
      ((functionFieldMap μ).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
        φ) : RationalFunctions X') =
      functionFieldMap μ (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) := by
    simp
  rw [this]
  exact μ.ord_functionFieldMap_of_isIso_stalkMap Q P hQ _

end Transfer

/-- The coefficient of a `ℚ`-Cartier pull-back along a prime divisor over which the stalk map is an
isomorphism. -/
private theorem coeff_eq_of_isPullback_qDivisor' {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} (E : Mori.PrimeDivisor X)
    (P : Mori.PrimeDivisor Y) (heq : f E.genericPoint = P.genericPoint)
    [IsIso (f.stalkMap E.genericPoint)] {B : QDivisor Y} (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (hB' : B.IsPullback f hB B') : B' E = B P := by
  have hm := QDivisor.cartierIndex_pos hBq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hBq
  obtain ⟨D', hD', hp⟩ := hB' _ hm D₀ hD₀ hD₀c
  have hc := MMP.Positivity.coeff_eq_of_isPullback E P heq hD₀c hp
  have h1 := congrArg (fun G : QDivisor X => G E) hD'
  have h2 := congrArg (fun G : QDivisor Y => G P) hD₀
  simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast] at h1 h2
  have hm' : (B.cartierIndex hBq : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  refine mul_left_cancel₀ hm' (h1.symm.trans (Eq.trans ?_ h2))
  exact congrArg (fun z : ℤ => (z : ℚ)) hc

/-- A prime divisor is horizontal over an integral scheme `U` exactly when its generic point lies
over the generic point of `U`. -/
private theorem isHorizontal_iff_map_genericPoint'' {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (P : MMP.Mori.PrimeDivisor X) :
    P.IsHorizontal π ↔ π P.genericPoint = _root_.genericPoint U := by
  have hs : (P.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  unfold MMP.Mori.PrimeDivisor.IsHorizontal
  rw [hs]
  constructor
  · intro h
    have h1 : Dense (closure {π P.genericPoint} : Set U) :=
      h.mono ((image_closure_subset_closure_image π.continuous).trans (by simp))
    have h2 : IsGenericPoint (π P.genericPoint) (Set.univ : Set U) := by
      simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
    exact ((genericPoint_spec U).eq h2).symm
  · intro h
    refine (dense_iff_closure_eq.mpr (genericPoint_spec U)).mono ?_
    rintro _ rfl
    exact ⟨P.genericPoint, subset_closure rfl, h⟩

/-- If `ψ` lies in the horizontal sections of `M`, then `div(φ) + M` is nonnegative along every
horizontal prime divisor, for `ψ` the image of `φ`. -/
private theorem coeff_nonneg_of_mem_horizontalSections' {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (M : QDivisor X) (φ : (RationalFunctions X)ˣ)
    (h : letI := functionFieldMapAlgebra f
      rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ∈ horizontalSections f M)
    (Q : MMP.Mori.PrimeDivisor X) (hQ : Q.IsHorizontal f) :
    (0 : ℚ) ≤ ((Q.ord φ : ℤ) : ℚ) + M.coeff Q := by
  have h1 : Q.divisorialValuation (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X))
      ≤ WithZero.exp ⌊M.coeff Q⌋ := h Q hQ
  have hψ : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  rw [Q.divisorialValuation_eq_exp_neg_ord hψ, WithZero.exp_le_exp,
    ← Q.ord_eq_ord_rationalFunctionsEquivFunctionField] at h1
  have h2 : ((⌊M.coeff Q⌋ : ℤ) : ℚ) ≤ M.coeff Q := Int.floor_le _
  have h3 : (-(Q.ord φ : ℤ) : ℚ) ≤ ((⌊M.coeff Q⌋ : ℤ) : ℚ) := by exact_mod_cast h1
  push_cast at h3
  linarith

/-- The pull-back of a unit of `K(X)` to `K(X')`. -/
private noncomputable abbrev unitPullback {X' X : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (ν : X' ⟶ X) [IsDominant ν] (φ : (RationalFunctions X)ˣ) :
    (RationalFunctions X')ˣ :=
  Units.map ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
    ((functionFieldMap ν).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ

section Matching

variable {k : Type u} [Field k] {X' X : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
  [IsNormal X'] [CompactSpace X'] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (ν : X' ⟶ X) [IsDominant ν]
  [LocallyOfFiniteType (ν ≫ sX)]

/-- The prime divisors `Q` of `X'` and `P` of `X` correspond under `ν`: the stalk map is an
isomorphism, and the coefficients of the pulled-back data agree. -/
private structure Matched {n : ℕ} (Ω : RationalPluriForms sX n 1) (φ : (RationalFunctions X)ˣ)
    (L : QDivisor X) (M : QDivisor X') (Q : Mori.PrimeDivisor X') (P : Mori.PrimeDivisor X) :
    Prop where
  eta : P.genericPoint = ν Q.genericPoint
  coeffL : M.coeff Q = L.coeff P
  coeffK : (divisorOfForm (pullbackRationalPluriForms sX ν Ω)).coeff Q = (divisorOfForm Ω).coeff P
  ord : Q.ord (unitPullback ν φ) = P.ord φ
  val : ∀ g : X.functionField, Q.divisorialValuation (functionFieldMap ν g) =
    P.divisorialValuation g

private lemma Matched.of_stalk {n : ℕ} (Ω : RationalPluriForms sX n 1)
    (φ : (RationalFunctions X)ˣ) {L : QDivisor X} (hLq : L.IsQCartier)
    {hD : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ L.supp}
    {M : QDivisor X'} (hM : L.IsPullback ν hD M) (hbij : Function.Bijective (functionFieldMap ν))
    (Q : Mori.PrimeDivisor X') (P : Mori.PrimeDivisor X) (hP : P.genericPoint = ν Q.genericPoint)
    [IsIso (ν.stalkMap Q.genericPoint)] : Matched ν Ω φ L M Q P :=
  { eta := hP
    coeffL := coeff_eq_of_isPullback_qDivisor' Q P hP.symm hLq hM
    coeffK := by
      rw [coeff_divisorOfForm, coeff_divisorOfForm]
      exact MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso
        ν hbij Q P hP.symm Ω
    ord := ord_unit_functionFieldMap_eq ν Q P hP φ
    val := divisorialValuation_functionFieldMap_eq ν Q P hP }

variable {Y C' : Scheme.{u}} [IsIntegral Y] [IsIntegral C'] {f : X ⟶ Y} {f' : X' ⟶ C'}
  {σ : C' ⟶ Y}

private lemma LocalIso.exists_matched (h : LocalIso ν f f' σ) {n : ℕ}
    (Ω : RationalPluriForms sX n 1) (φ : (RationalFunctions X)ˣ) {L : QDivisor X}
    (hLq : L.IsQCartier)
    {hD : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ L.supp}
    {M : QDivisor X'} (hM : L.IsPullback ν hD M) (hbij : Function.Bijective (functionFieldMap ν))
    (Q : Mori.PrimeDivisor X') (hQ : f' Q.genericPoint = genericPoint C') :
    ∃ P : Mori.PrimeDivisor X, f P.genericPoint = genericPoint Y ∧ Matched ν Ω φ L M Q P := by
  obtain ⟨P, hP, hiso, hPY⟩ := h.exists_primeDivisor_image Q hQ
  haveI := hiso
  exact ⟨P, hPY, Matched.of_stalk ν Ω φ hLq hM hbij Q P hP⟩

private lemma LocalIso.exists_matched' (h : LocalIso ν f f' σ) {n : ℕ}
    (Ω : RationalPluriForms sX n 1) (φ : (RationalFunctions X)ˣ) {L : QDivisor X}
    (hLq : L.IsQCartier)
    {hD : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ L.supp}
    {M : QDivisor X'} (hM : L.IsPullback ν hD M) (hbij : Function.Bijective (functionFieldMap ν))
    (P : Mori.PrimeDivisor X) (hP : f P.genericPoint = genericPoint Y) :
    ∃ Q : Mori.PrimeDivisor X', f' Q.genericPoint = genericPoint C' ∧
      Matched ν Ω φ L M Q P := by
  obtain ⟨Q, hQ, hQP, hiso⟩ := h.exists_primeDivisor_preimage P hP
  haveI := hiso
  exact ⟨Q, hQ, Matched.of_stalk ν Ω φ hLq hM hbij Q P hQP.symm⟩

private lemma coeff_nsmul_qDivisor {Z : Scheme.{u}} (i : ℕ) (D : QDivisor Z)
    (Q : Mori.PrimeDivisor Z) : (i • D).coeff Q = i * D.coeff Q := by
  simp [DivisorWithCoeffs.coeff]

/-- The horizontal sections of the pulled-back divisor on the model are the span of the pulled-back
section. -/
private lemma horizontalSections_eq_model [IsDominant f] [IsDominant f'] [IsDominant σ]
    (h : LocalIso ν f f' σ)
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (φ : (RationalFunctions X)ˣ) {L : QDivisor X}
    (hLq : L.IsQCartier)
    {hD : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ L.supp}
    {M : QDivisor X'} (hM : L.IsPullback ν hD M) (hbij : Function.Bijective (functionFieldMap ν))
    (b i : ℕ)
    (hV : letI := functionFieldMapAlgebra f
      horizontalSections f (i • ((b : ℚ) • L)) = Submodule.span Y.functionField
        {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ^ i})
    (hG : ∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = genericPoint C' →
      0 ≤ ((Q.ord (unitPullback ν φ) : ℤ) : ℚ) + b * M.coeff Q) :
    letI := functionFieldMapAlgebra f'
    horizontalSections f' (i • ((b : ℚ) • M)) = Submodule.span C'.functionField
      {rationalFunctionsEquivFunctionField X' (unitPullback ν φ : RationalFunctions X') ^ i} := by
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra f'
  have hψ' : rationalFunctionsEquivFunctionField X' (unitPullback ν φ : RationalFunctions X') =
      functionFieldMap ν (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) := by
    simp
  apply le_antisymm
  · intro g hg
    obtain ⟨ψ0, rfl⟩ := hbij.2 g
    have hψ0 : ψ0 ∈ horizontalSections f (i • ((b : ℚ) • L)) := by
      intro P hP
      have hPY := (isHorizontal_iff_map_genericPoint'' f P).1 hP
      obtain ⟨Q, hQ, hmatch⟩ := h.exists_matched' ν Ω φ hLq hM hbij P hPY
      have hQh : Q.IsHorizontal f' := (isHorizontal_iff_map_genericPoint'' f' Q).2 hQ
      have e1 : (i • ((b : ℚ) • M)).coeff Q = (i • ((b : ℚ) • L)).coeff P := by
        rw [coeff_nsmul_qDivisor, coeff_nsmul_qDivisor, DivisorWithCoeffs.coeff_smul,
          DivisorWithCoeffs.coeff_smul, hmatch.coeffL]
      have h2 := hg Q hQh
      change Q.divisorialValuation (functionFieldMap ν ψ0) ≤ WithZero.exp ⌊(i • ((b : ℚ) • M)).coeff Q⌋
        at h2
      rw [hmatch.val ψ0, e1] at h2
      exact h2
    rw [hV] at hψ0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hψ0
    refine Submodule.mem_span_singleton.2 ⟨functionFieldMap σ c, ?_⟩
    rw [← hc, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hψ']
    have hcomm : ν ≫ f = f' ≫ σ := h.comm
    have h3 := MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply ν f c
    have h4 := MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f' σ c
    have h5 := congrFun (congrArg DFunLike.coe
      (MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm)) c
    change functionFieldMap f' (functionFieldMap σ c) * _ = functionFieldMap ν
      (functionFieldMap f c) * _
    rw [h3, h4, h5]
  · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
    intro Q hQ
    have hQ' := (isHorizontal_iff_map_genericPoint'' f' Q).1 hQ
    have hne : rationalFunctionsEquivFunctionField X' (unitPullback ν φ : RationalFunctions X') ≠
        0 := ((unitPullback ν φ).isUnit.map (rationalFunctionsEquivFunctionField X')).ne_zero
    show Q.divisorialValuation (rationalFunctionsEquivFunctionField X'
      (unitPullback ν φ : RationalFunctions X') ^ i) ≤
        WithZero.exp ⌊(i • ((b : ℚ) • M)).coeff Q⌋
    rw [map_pow, Q.divisorialValuation_eq_exp_neg_ord hne,
      ← Q.ord_eq_ord_rationalFunctionsEquivFunctionField, ← WithZero.exp_nsmul,
      WithZero.exp_le_exp, coeff_nsmul_qDivisor, DivisorWithCoeffs.coeff_smul]
    refine Int.le_floor.2 ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) i) (hG Q hQ')
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_natCast, smul_eq_mul]
    nlinarith

end Matching

/-- The function field of the source of a birational morphism is finite over that of the
target. -/
private theorem moduleFinite_of_isBirationalMorphism'' {Y' Y : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Y'] (σ : Y' ⟶ Y) [IsDominant σ] (hσ : IsBirationalMorphism σ) :
    letI := functionFieldMapAlgebra σ
    Module.Finite Y.functionField Y'.functionField := by
  letI := functionFieldMapAlgebra σ
  have hs : Function.Surjective (Algebra.linearMap Y.functionField Y'.functionField) :=
    hσ.functionFieldMap_bijective.2
  exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField Y'.functionField) hs

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective'' {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant'' {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsDominant g] : Function.Surjective g := by
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hd : DenseRange g := IsDominant.denseRange (f := g)
  intro y
  have : Set.range g = Set.univ := by
    rw [← hc.closure_eq]; exact hd.closure_eq
  have hy : y ∈ Set.range g := this ▸ Set.mem_univ y
  exact hy

/-- A projective morphism (in the sense of `Proj` of a graded algebra) onto a scheme which is
H-projective over a field is H-projective. -/
private theorem isProjectiveMorphism_of_isProjective_of_target' {k : Type u} [Field k]
    {Y Z : Scheme.{u}} (sZ : Z ⟶ Spec (.of k)) (hsZ : IsProjectiveMorphism sZ) (f : Y ⟶ Z)
    (hf : IsProjective f) : IsProjectiveMorphism f := by
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨L, hL, hLa⟩ := exists_isAmple_of_isQuasiProjective sZ _
    (Stacks.Ample.isAmple_unitModule_of_isAffine _)
    (isQuasiProjective_of_isHQuasiProjective _
      (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.1 hsZ).1)
  haveI := hL
  exact isProjectiveMorphism_of_isProjective f L hLa hf

/-- A generic point maps outside the support of any divisor with coefficients under a dominant
morphism. -/
private theorem notMem_supp_of_isDominant' {R : Type*} [Zero R] {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace Y] (f : Y ⟶ X) [IsDominant f]
    (D : DivisorWithCoeffs R X) (Z : irreducibleComponents Y) :
    f (componentGenericPoint Y Z) ∉ D.supp := by
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  have hZ : (Z.1 : Set Y) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  have hgen : IsGenericPoint (componentGenericPoint Y Z) Set.univ := by
    have := isGenericPoint_componentGenericPoint Y Z
    rwa [hZ] at this
  have hfgen : closure {f (componentGenericPoint Y Z)} = Set.univ := by
    have := (hgen.image f.continuous).def
    rwa [Set.image_univ, f.denseRange.closure_range] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hmem
  have hall : ∀ y : X, y ≤ E.genericPoint := fun y => by
    refine specializes_iff_mem_closure.mpr ?_
    have hcl : closure {f (componentGenericPoint Y Z)} ⊆ closure {E.genericPoint} :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
    refine hcl ?_
    rw [hfgen]
    trivial
  have hmax : IsMax E.genericPoint := fun y _ => hall y
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- A birational morphism restricts to an open immersion on a nonempty open subscheme. -/
private theorem exists_isOpenImmersion_of_isBirationalMorphism' {X Y : Scheme.{u}} [Nonempty Y]
    {f : Y ⟶ X} (hf : IsBirationalMorphism f) :
    ∃ W : Y.Opens, (W : Set Y).Nonempty ∧ IsOpenImmersion (W.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW.nonempty, ?_⟩
  have : W.ι ≫ f = Y.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (Y.homOfLE (le_top : W ≤ ⊤) ≫ Y.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- A separated birational morphism of finite type onto a Noetherian scheme is an isomorphism
over an open neighbourhood of the image of the generic point. -/
private theorem exists_open_isIso_of_isBirationalMorphism' {X Y : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    (hf : IsBirationalMorphism f) :
    ∃ V : X.Opens, f (genericPoint Y) ∈ V ∧ IsIso (f ∣_ V) := by
  haveI := hf.isDominant
  haveI : IrreducibleSpace X := by
    have h : IsIrreducible (Set.univ : Set X) := by
      have h := (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
      have h2 := h.closure
      rwa [Set.image_univ, (IsDominant.denseRange (f := f)).closure_range] at h2
    exact { isPreirreducible_univ := h.isPreirreducible, toNonempty := ⟨h.nonempty.some⟩ }
  obtain ⟨W, hWne, hW⟩ := exists_isOpenImmersion_of_isBirationalMorphism' hf
  haveI := hW
  have hη : genericPoint Y ∈ W :=
    ((genericPoint_spec Y).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  let y : W.toScheme := ⟨genericPoint Y, hη⟩
  have h1 : IsIso ((W.ι ≫ f).stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (W.ι ≫ f) y
  rw [Scheme.Hom.stalkMap_comp] at h1
  have h2' : IsIso (W.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι y
  have h2 : IsIso (f.stalkMap (W.ι y)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (W.ι y)) (W.ι.stalkMap y) h2' h1
  have h3 : IsIso (f.stalkMap (genericPoint Y)) := h2
  have hη' : f (genericPoint Y) = genericPoint X := map_genericPoint_of_isDominant f
  have hbir : IsBirational f := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, ← hη']
      exact Set.bijOn_singleton.mpr rfl
    · obtain rfl : x = genericPoint Y := by
        rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      exact h3
  obtain ⟨V, hV, hiso⟩ := exists_isIso_restrict_of_mem_genericPoints f hbir (genericPoint X)
    (Stacks.Chow.genericPoint_mem_genericPoints X)
  exact ⟨V, by rwa [hη'], hiso⟩

/-- The normalization of the closure `Z` is a projective variety. -/
private lemma isProjectiveVariety_indν {k : Type u} [Field k] {X Y C' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sC : C' ⟶ Spec (.of k)} {f : X ⟶ Y}
    (hf : IsContraction k sY sX f) (hX : Mori.IsProjectiveVariety k sX)
    (hY : Mori.IsProjectiveVariety k sY) [IsIntegral C'] (σ : C' ⟶ Y) (hσs : σ ≫ sY = sC)
    (hC : Mori.IsProjectiveVariety k sC) [IsIntegral X] [IsIntegral (inducedClosure f σ).subscheme]
    [IsIntegral (indNorm f σ)] [IsFinite (indJ f σ)]
    (hvar : Mori.IsVariety k (indν f σ ≫ sX)) : Mori.IsProjectiveVariety k (indν f σ ≫ sX) := by
  have hsX : f ≫ sY = sX := hf.comp_eq
  haveI : IsSeparated sY := hY.toIsSeparated
  have hfp : IsProjectiveMorphism f := isProjectiveMorphism_of_isProjective_of_target' sY
    hY.isProjective f (IsProjective.of_comp f sY (hsX ▸ hX.isProjective.isProjective))
  have hZp : IsProjectiveMorphism ((inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC) :=
    (MMP.isProjectiveMorphism_of_isClosedImmersion _).comp
      ((hfp.baseChange σ).comp hC.isProjective)
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨L, hL, hLa⟩ := exists_isAmple_of_isProjectiveMorphism
    ((inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC)
    (Stacks.Ample.unitModule (Spec (.of k))) (Stacks.Ample.isAmple_unitModule_of_isAffine _) hZp
  haveI := hL
  have hjp := isProjectiveMorphism_of_isFinite (indJ f σ) L hLa
  refine (Mori.isProjectiveVariety_iff k _).2 ⟨hvar, ?_⟩
  have hcomm : indν f σ ≫ sX = indJ f σ ≫
      ((inducedClosure f σ).subschemeι ≫ pullback.snd f σ ≫ sC) := by
    rw [← hσs, ← hsX]
    simp only [Category.assoc]
    rw [← Category.assoc (pullback.fst f σ) f sY, pullback.condition, Category.assoc]
  rw [hcomm]
  exact hjp.comp hZp

/-- The coefficients of `Δ - (1/b)(div φ + b(K + Δ))` are those of `-K - (1/b) div φ`. -/
private theorem coeff_boundary_eq' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (K : Divisor X) (Δ : QDivisor X) (b : ℕ) (hb : 1 ≤ b)
    (φ : (RationalFunctions X)ˣ) (Q : MMP.Mori.PrimeDivisor X) :
    (Δ - (b : ℚ)⁻¹ • (Divisor.toQDivisor (principalDivisor φ) +
        (b : ℚ) • (Divisor.toQDivisor K + Δ))).coeff Q =
      -(K.coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_sub,
    DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
  field_simp
  ring

/-- **A Fujino–Mori model exists.** Let `f : X ⟶ Y` be a contraction of normal projective varieties
over a field of characteristic zero, `K_X = div_X(Ω)` with `Ω ≠ 0`, `(X, Δ)` klt, `b ≥ 1` with
`bΔ` integral, and `φ` a rational function with `V(f, ib(K_X + Δ)) = k(Y) φ^i` for every `i ≥ 1`.
Then `(f, Ω, Δ, b, φ)` has a Fujino–Mori model `(C', σ, X', ν, f')`, with derived data
`Θ'`, `φ'` and `G'`. -/
@[mmp "thm_cbf_canonical_bundle_formula_model"]
public theorem exists_isFujinoMoriModel {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : Mori.IsProjectiveVariety k sX) (hY : Mori.IsProjectiveVariety k sY)
    (f : X ⟶ Y) [IsDominant f] (hf : IsContraction k sY sX f)
    (n : ℕ) (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (Δ : QDivisor X)
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    (b : ℕ) (hb : 1 ≤ b) (hbΔ : ∀ P, ∃ m : ℤ, (b : ℚ) * Δ.coeff P = m)
    (φ : (RationalFunctions X)ˣ)
    (hV : letI := functionFieldMapAlgebra f
      ∀ i : ℕ, 1 ≤ i →
        horizontalSections f (i • ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) =
          Submodule.span Y.functionField
            {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ^ i}) :
    ∃ (C' : Scheme.{u}) (sC : C' ⟶ Spec (.of k)) (_ : IsIntegral C')
      (_ : IsLocallyNoetherian C') (_ : IsNormal C') (σ : C' ⟶ Y)
      (X' : Scheme.{u}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
      (_ : CompactSpace X') (ν : X' ⟶ X) (_ : IsDominant ν) (_ : LocallyOfFiniteType (ν ≫ sX))
      (f' : X' ⟶ C') (_ : IsDominant f') (Θ' : QDivisor X') (φ' : (RationalFunctions X')ˣ)
      (G' : QDivisor X'),
      IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G' := by
  classical
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hb0' : (b : ℝ) ≠ 0 := by positivity
  have hXnv : IsNormalVariety k sX := ⟨hf.isVariety_source, inferInstance⟩
  have hYnv : IsNormalVariety k sY := ⟨hf.isVariety_target, inferInstance⟩
  have hsX : f ≫ sY = sX := hf.comp_eq
  obtain ⟨C', sC, hCi, hCln, hCn, σ, hCsm, hCproj, hσs, hσpm, hσbir, hQ⟩ :=
    hf.exists_equidimensional_smooth_model hX hY
  haveI := hCi
  haveI := hCln
  haveI := hCn
  haveI hσd : IsDominant σ := hσbir.isDominant
  haveI hσp : IsProper σ := (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.1 hσpm).2
  have hCv : Mori.IsVariety k sC := hCproj.toIsVariety
  have hCnv : IsNormalVariety k sC := ⟨hCv, inferInstance⟩
  have hZv := isIntegral_inducedClosure hf hCv σ
  haveI hZi : IsIntegral (inducedClosure f σ).subscheme := hZv.toIsIntegral
  obtain ⟨hNi, hNln, hNn, hNc, hνd, hνlft, hJfin⟩ := indNorm_facts hf σ hσs hZv
  haveI := hNi
  haveI := hNln
  haveI := hNn
  haveI := hNc
  haveI := hνd
  haveI := hνlft
  haveI := hJfin
  have hcomm : indν f σ ≫ f = indf f σ ≫ σ := by
    simp only [Category.assoc]; rw [pullback.condition]
  have hα := moduleFinite_of_isBirationalMorphism'' σ hσbir
  -- the divisors
  have hq : (Divisor.toQDivisor (divisorOfForm Ω) + Δ).IsQCartier := by
    refine QDivisor.isQCartier_of_isCartierCombination ?_
    have := hklt.2.2.1
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
  have hD : ∀ Z : irreducibleComponents (indNorm f σ), indν f σ (componentGenericPoint _ Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + Δ).supp :=
    notMem_supp_of_isDominant' (indν f σ) _
  set M : QDivisor (indNorm f σ) := (Divisor.toQDivisor (divisorOfForm Ω) + Δ).pullback hq hD
    with hMdef
  have hM : (Divisor.toQDivisor (divisorOfForm Ω) + Δ).IsPullback (indν f σ) hD M :=
    QDivisor.isPullback_pullback hq hD
  set K' : Divisor (indNorm f σ) := divisorOfForm (pullbackRationalPluriForms sX (indν f σ) Ω)
    with hK'
  set Θ' : QDivisor (indNorm f σ) := M - Divisor.toQDivisor K' with hΘ'
  have hΘ : Divisor.toQDivisor K' + Θ' = M := by rw [hΘ']; abel
  set φ' : (RationalFunctions (indNorm f σ))ˣ := unitPullback (indν f σ) φ with hφ'
  set G' : QDivisor (indNorm f σ) := Divisor.toQDivisor (principalDivisor φ') +
    (b : ℚ) • (Divisor.toQDivisor K' + Θ') with hG'
  set B : QDivisor X := Δ - (b : ℚ)⁻¹ • (Divisor.toQDivisor (principalDivisor φ) +
        (b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) with hB
  set B' : QDivisor (indNorm f σ) := Θ' - (b : ℚ)⁻¹ • G' with hB'
  -- the induced fibration
  have hpbφ := Divisor.isPullback_principalDivisor_functionFieldMap (indν f σ) φ
  have hRC : IsRCartierPullback (indν f σ)
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor K' + QDivisor.toRDivisor B') := by
    refine ⟨1, fun _ => -(b : ℝ)⁻¹, fun _ => principalDivisor φ, fun _ => principalDivisor φ',
      fun _ => Divisor.isCartier_principalDivisor φ, ?_, fun _ => ⟨_, hpbφ⟩, ?_⟩
    · ext Q
      have h1 : B.coeff Q = -((divisorOfForm Ω).coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ) :=
        coeff_boundary_eq' (divisorOfForm Ω) Δ b hb φ Q
      simp only [DivisorWithCoeffs.coeff_add, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
        Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, coeff_principalDivisor, smul_eq_mul,
        h1]
      push_cast
      ring
    · ext Q
      have h1 : B'.coeff Q = -(K'.coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ' : ℚ) :=
        coeff_boundary_eq' K' Θ' b hb φ' Q
      simp only [DivisorWithCoeffs.coeff_add, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
        Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, coeff_principalDivisor, smul_eq_mul,
        h1]
      push_cast
      ring
  have hDzero : ∀ T : irreducibleComponents C', σ (componentGenericPoint C' T) ∉
      (0 : QDivisor Y).supp := notMem_supp_of_isDominant' σ _
  have hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ 0 (indν f σ) (indf f σ)
      (QDivisor.toRDivisor B') φ' 0 := by
    unfold IsInducedFibration
    refine ⟨hZi, Iso.refl _, (Category.id_comp _).symm, (Category.id_comp _).symm, hRC, rfl,
      hDzero, ?_⟩
    intro N hN D hD hDc
    have hD0 : D = 0 := Divisor.toQDivisor_injective (by rw [hD, smul_zero, map_zero])
    subst hD0
    exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  -- klt-trivial
  have hV1 : letI := functionFieldMapAlgebra f
      horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) =
        Submodule.span Y.functionField
          {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)} := by
    simpa only [one_smul, pow_one] using hV 1 le_rfl
  have hkt := isKltTrivialFibration_of_horizontalSections_eq_span sX sY f hf hYnv n Ω hΩ Δ hklt b
    hb hbΔ φ hV1
  obtain ⟨hf'd, e', he'⟩ := hind.exists_ringEquiv_tensorProduct_functionField hf hα
  haveI := hf'd
  have hd := IsKltTrivialFibration.of_isInducedFibration hkt hCnv hσs hα hind
  obtain ⟨hνprop, hνsurj, -⟩ := hind.isProper_surjective_finite_functionField hf hα
  haveI := hνprop
  haveI : LocallyOfFiniteType (indν f σ) := locallyOfFiniteType_of_comp (indν f σ) sX
  have hcontr0 := hind.isContraction hf hCv
  have hf'sC : indf f σ ≫ sC = indν f σ ≫ sX := by
    rw [← hσs, ← hsX, ← Category.assoc, ← hcomm, Category.assoc]
  have hcontr : IsContraction k sC (indν f σ ≫ sX) (indf f σ) := by rwa [hf'sC] at hcontr0
  have hbijν : Function.Bijective (functionFieldMap (indν f σ)) := by
    refine ⟨(functionFieldMap (indν f σ)).injective, fun x => ?_⟩
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra σ
    obtain ⟨t, rfl⟩ := e'.surjective x
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a c =>
      obtain ⟨d, rfl⟩ := hσbir.functionFieldMap_bijective.2 c
      refine ⟨a * functionFieldMap f d, ?_⟩
      rw [he', map_mul,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply (indν f σ) f d,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply (indf f σ) σ d,
        MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  have hbirν : IsBirationalMorphism (indν f σ) :=
    isBirationalMorphism_of_functionFieldMap_bijective'' (indν f σ) hbijν
  -- the local isomorphism over the generic point
  haveI := hY.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨U, hηU', hUiso⟩ := exists_open_isIso_of_isBirationalMorphism' σ hσbir
  haveI := hUiso
  have hηU : genericPoint Y ∈ U := by rwa [apply_genericPoint_eq_genericPoint σ] at hηU'
  have hLI : LocalIso (indν f σ) f (indf f σ) σ :=
    { comm := hcomm
      gen := apply_genericPoint_eq_genericPoint σ
      stalk := fun x' hx' => isIso_stalkMap_induced f σ U hηU x' hx'
      inj := fun c hc => eq_of_apply_eq_of_isIso_restrict σ U (by rw [hc]; exact hηU)
        (by rw [apply_genericPoint_eq_genericPoint σ]; exact hηU)
        (hc.trans (apply_genericPoint_eq_genericPoint σ).symm)
      surj := surjective_of_isProper_of_isDominant'' _ }
  -- the coefficient data
  have hψV : letI := functionFieldMapAlgebra f
      rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ∈
        horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) := by
    letI := functionFieldMapAlgebra f
    rw [hV1]
    exact Submodule.mem_span_singleton_self _
  have hG : ∀ P : Mori.PrimeDivisor X, f P.genericPoint = genericPoint Y →
      0 ≤ (P.ord φ : ℚ) + b * (((divisorOfForm Ω).coeff P : ℚ) + Δ.coeff P) := by
    intro P hP
    have := coeff_nonneg_of_mem_horizontalSections' f _ φ hψV P
      ((isHorizontal_iff_map_genericPoint'' f P).2 hP)
    simpa only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, smul_eq_mul] using this
  have hGM : ∀ Q : Mori.PrimeDivisor (indNorm f σ), indf f σ Q.genericPoint = genericPoint C' →
      0 ≤ ((Q.ord φ' : ℤ) : ℚ) + b * M.coeff Q := by
    intro Q hQ
    obtain ⟨P, hPY, hm⟩ := hLI.exists_matched (indν f σ) Ω φ hq hM hbijν Q hQ
    have h1 := hG P hPY
    have hMQ : M.coeff Q = ((divisorOfForm Ω).coeff P : ℚ) + Δ.coeff P := by
      rw [hm.coeffL]
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    rw [hMQ, show Q.ord φ' = P.ord φ from hm.ord]
    exact h1
  have hbpos : ∀ Q : Mori.PrimeDivisor (indNorm f σ), indf f σ Q.genericPoint = genericPoint C' →
      0 ≤ G'.coeff Q ∧ 0 ≤ Θ'.coeff Q := by
    intro Q hQ
    obtain ⟨P, hPY, hm⟩ := hLI.exists_matched (indν f σ) Ω φ hq hM hbijν Q hQ
    have hMQ : M.coeff Q = ((divisorOfForm Ω).coeff P : ℚ) + Δ.coeff P := by
      rw [hm.coeffL]
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    have hKQ : (K'.coeff Q : ℚ) = ((divisorOfForm Ω).coeff P : ℚ) := by exact_mod_cast hm.coeffK
    have hΔP : (0 : ℚ) ≤ Δ.coeff P := by
      have := (hklt.1.isBoundary P).1
      simp only [QDivisor.coeff_toRDivisor] at this
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · have h1 := hGM Q hQ
      have h2 : G'.coeff Q = ((Q.ord φ' : ℤ) : ℚ) + b * M.coeff Q := by
        have h3 := congrArg (fun D : QDivisor (indNorm f σ) => D.coeff Q) hΘ
        simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at h3
        simp only [hG', DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
          Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
        rw [h3]
      rw [h2]; exact h1
    · have h2 : Θ'.coeff Q = M.coeff Q - K'.coeff Q := by
        simp only [hΘ', DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor]
      rw [h2, hMQ, hKQ]; linarith
  have hc : ∀ i : ℕ, 1 ≤ i →
      (letI := functionFieldMapAlgebra (indf f σ);
        horizontalSections (indf f σ) (i • ((b : ℚ) • (Divisor.toQDivisor K' + Θ'))) =
          Submodule.span C'.functionField
            {rationalFunctionsEquivFunctionField (indNorm f σ)
              (φ' : RationalFunctions (indNorm f σ)) ^ i}) := by
    intro i hi
    rw [hΘ]
    exact horizontalSections_eq_model (indν f σ) hLI Ω φ hq hM hbijν b i
      (by letI := functionFieldMapAlgebra f; exact hV i hi) hGM
  haveI : Smooth sC := hCsm.toSmooth
  haveI : LocallyOfFinitePresentation sC := inferInstance
  refine ⟨C', sC, hCi, hCln, hCn, σ, indNorm f σ, hNi, hNln, hNn, hNc, indν f σ, hνd, hνlft,
    indf f σ, hf'd, Θ', φ', G', ?_⟩
  refine ⟨hf, hX, hY, hΩ, hklt.2.1, hq, hb, hCproj, (Mori.isSmoothScheme_iff sC).2 inferInstance,
    hσs, hσpm.isProjective, hσbir,
    isProjectiveVariety_indν hf hX hY σ hσs hCproj hcontr.isVariety_source, hνprop, hbirν,
    hcontr, hcomm, ⟨hD, by rw [hΘ]; exact hM⟩, rfl, rfl,
    fun Q => hQ n Ω (QDivisor.toRDivisor B) φ 0 (indNorm f σ) (indν f σ) (indf f σ)
      (QDivisor.toRDivisor B') φ' 0 hind Q,
    hbpos, hc, hd⟩

end MMP.Flips
