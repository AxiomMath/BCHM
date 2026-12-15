module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Compactification.DivisorClosure
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Compactification.NormalProjectiveCompactification
public import MMP.AlgebraicGeometry.MMP.Compactification.ProjectiveMorphismCompactification
public import MMP.AlgebraicGeometry.MMP.MinimalModel.QFactorialSmallCrepantModel
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Curves.LiftAlongProperSurjection
public import MMP.AlgebraicGeometry.Morphisms.FiniteOfProperFiniteFibres
public import MMP.AlgebraicGeometry.Morphisms.Birational.IsoOfIntegralOntoNormal
public import MMP.AlgebraicGeometry.Positivity.ZeroBigOverBirational
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.BasepointFree.BigAdjointSemiample
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.SurfaceMatrix
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.Morphisms.Birational.TwoOutOfThree

/-!
# Klt compactifications

Let `n` be a natural number such that every klt pair of dimension `n` with big boundary, whose log
canonical divisor is effective up to `ℝ`-linear equivalence, has a log terminal model
(`BCHM.ExistenceOfLogTerminalModels n`). Let `U` be a normal quasi-projective complex variety,
`π : X ⟶ U` a projective morphism from a variety `X` of dimension `n`, and `(X, Δ)` a klt pair.
Then `π` extends to a projective morphism `π̄ : X̄ ⟶ Ū` of normal projective varieties: there are
open immersions `ι : U ⟶ Ū` and `j : X ⟶ X̄` with `π̄ ∘ j = ι ∘ π` and `j(X) = π̄⁻¹(ι(U))`, and
`(X̄, Δ̄)` is a klt pair, where `Δ̄` is the closure of `Δ` in `X̄`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_kltCompactification`: the klt compactification of a
  projective morphism carrying a klt pair, assuming the existence of log terminal models in the
  dimension of the source.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, with a structure morphism to `Spec ℂ`. The klt
condition is `Flips.IsKawamataLogTerminal` with respect to an explicit canonical divisor; it
contains that the variety is normal, that the boundary is effective, that `K + Δ` is `ℝ`-Cartier
and that the dimension is `n`, so `(X, Δ)` is a klt pair of dimension `n`. On `X̄` the canonical
divisor is existentially quantified. The scheme-theoretic properties under which the predicates on
divisors are stated (integral, locally Noetherian, normal, quasi-compact, locally of finite type)
are instances on `X` and existential instances on `X̄`; they follow from `X` and `X̄` being normal
varieties.

The condition `j(X) = π̄⁻¹(ι(U))` is the equality of open subschemes
`j.opensRange = π̄ ⁻¹ᵁ ι.opensRange`. The closure `Δ̄` is `Mori.DivisorWithCoeffs.closure j Δ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §2.4
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- An isomorphism is projective. -/
private theorem isProjective_of_isIso' {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

private theorem toRationalMap_ofIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

private theorem symm_ofIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]

private theorem isInverse_of_isIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    MMP.Mori.RationalMap.IsInverse f.toRationalMap (inv f).toRationalMap := by
  refine ⟨Scheme.PartialIso.ofIso (asIso f), toRationalMap_ofIso' f, ?_⟩
  rw [symm_ofIso']
  exact toRationalMap_ofIso' (inv f)

private theorem isSeparated_terminal_of' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (M : Divisor X)
    (hB : ∀ Z : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X Z) ∉ M.supp) :
    M.IsPullback (𝟙 X) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 X) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint X E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint X E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions X) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- An `ℝ`-divisor pulled back along the identity. -/
private theorem isRCartierPullback_id' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    isPullback_id' (L j) _⟩, hD⟩

/-- **Klt along a proper birational morphism under which `K + Δ` is a pull-back.** Let
`q : Y ⟶ Z` be a projective birational morphism of normal complex varieties, projective over a
common base, and `(Y, Δ)` klt with `K_Y + Δ = q^* D'` for an `ℝ`-Cartier divisor `D'` on `Z`.
Then `(Z, q_* Δ)` is klt with canonical divisor `q_* K_Y`. -/
private theorem isKawamataLogTerminal_transformDivisor_of_isRCartierPullback
    {Y Z U' : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    {π : Y ⟶ U'} {πZ : Z ⟶ U'} (hπ : IsGrothendieckProjective π)
    (hπZ : IsGrothendieckProjective πZ)
    (q : Y ⟶ Z) (hqs : q ≫ sZ = sY) (hqp : IsGrothendieckProjective q)
    (hqb : IsBirationalMorphism q) (hqπ : q ≫ πZ = π) {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (hΔ : IsKawamataLogTerminal sY n K Δ) (hZ : IsNormalVariety ℂ sZ) {D' : RDivisor Z}
    (hpb : IsRCartierPullback q D' (Divisor.toRDivisor K + Δ)) :
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor q.toRationalMap K)
      (Mori.RationalMap.transformDivisor q.toRationalMap Δ) := by
  classical
  have hY : IsNormalVariety ℂ sY := hΔ.1.isNormalVariety
  have hYq : IsNormalVariety ℂ (q ≫ sZ) := hqs ▸ hY
  haveI : IsProper q := hqp.isProper
  haveI : IsProper πZ := hπZ.isProper
  haveI : IsDominant q := hqb.isDominant
  haveI := isSeparated_terminal_of' hZ
  have hover : MMP.Flips.RationalMap.IsOver π πZ q.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, ← hqπ, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hcodim := RationalMap.isMorphismInCodimOne_of_isOver hY π πZ q.toRationalMap hover
  have hnotinv : ∀ F, ¬ RationalMap.IsInverseExceptional q.toRationalMap F := by
    intro F hF
    obtain ⟨E, hE, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hZ hYq hqb F
    exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q E F).2 hE)
  have hpush : Mori.RationalMap.transformDivisor q.toRationalMap
      (Divisor.toRDivisor K + Δ) = D' :=
    transformDivisor_of_isRCartierPullback hZ hYq hqb hpb
  obtain ⟨m, r, L, L', hL, hD', hpbj, hG⟩ := hpb
  have hL' : ∀ j, (L' j).IsCartier := fun j => (hpbj j).choose_spec.isCartier (hL j)
  have hid : IsRCartierPullback (𝟙 Y) (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor K + Δ) :=
    isRCartierPullback_id' hL' hG
  have hcr : IsCommonResolution sY sZ q.toRationalMap (𝟙 Y) q :=
    { isNormalVariety := by rw [Category.id_comp]; exact hY
      isGrothendieckProjective_fst := AlgebraicGeometry.isProjective_id Y
      isBirationalMorphism_fst := isBirationalMorphism_of_isIso _
      isGrothendieckProjective_snd := hqp
      isBirationalMorphism_snd := hqb
      comp_eq_comp := by rw [Category.id_comp]; exact hqs
      exists_isInverse_compHom := by
        refine ⟨Scheme.Hom.toRationalMap (𝟙 Y), ?_, ?_⟩
        · simpa using isInverse_of_isIso' (𝟙 Y)
        · rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
            ← Scheme.RationalMap.compHom_toRationalMap]
          simp }
  have hnp : MMP.BCHM.RationalMap.IsNonPositive sY sZ π πZ q.toRationalMap
      (Divisor.toRDivisor K + Δ) := by
    refine ⟨⟨hπ, hπZ, hqb, hover, hcodim, hnotinv⟩, Y, 𝟙 Y, q, hcr, inferInstance, inferInstance,
      Divisor.toRDivisor K + Δ, Divisor.toRDivisor K + Δ, hid, ?_, by simp, ?_⟩
    · rw [hpush]
      exact ⟨m, r, L, L', hL, hD', hpbj, hG⟩
    · intro P hP
      simp at hP
  exact MMP.BCHM.RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hΔ hZ

private theorem residueFieldDegree_of_isOpenImmersion' {X Y : Scheme.{0}} (g : X ⟶ Y)
    [IsOpenImmersion g] (x : X) : residueFieldDegree g x = 1 := by
  unfold residueFieldDegree
  letI := (g.residueFieldMap x).hom.toAlgebra
  have hb : Function.Bijective (algebraMap (Y.residueField (g x)) (X.residueField x)) := by
    have : IsIso (g.residueFieldMap x) := inferInstance
    exact ((asIso (g.residueFieldMap x)).commRingCatIsoToRingEquiv).bijective
  let e := AlgEquiv.ofBijective (Algebra.ofId (Y.residueField (g x)) (X.residueField x)) hb
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

private theorem not_isProperCurve_of_isContractedBy' {X Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} [IsSeparated sY]
    {sX : X ⟶ Spec (.of ℂ)} (f : X ⟶ Y) (hf : f ≫ sY = sX) (C : ProperCurve sX)
    (hC : C.IsContractedBy f) : ¬ IsProperCurve sY (f C.point) := by
  subst hf
  refine C.not_isProperCurve_of_forall_eq f (y := f.base C.point) fun z => hC _ ?_
  rw [← C.range_ι]
  exact ⟨z, rfl⟩

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := isSeparated_terminal_of' $hX))

/-- **A pull-back from the base has degree zero on contracted curves.** Let `y : Y ⟶ X₀` be a
morphism of normal varieties over `ℂ`, `U ⊆ X₀` open and `D` an `ℝ`-Cartier divisor on `Y` whose
restriction to `y⁻¹(U)` is the pull-back of an `ℝ`-divisor on `U`. Then `D · C = 0` for every
curve `C` contracted by `y` with image in `U`. -/
private theorem intNum_eq_zero_of_isRCartierPullback_restrict
    {Y X0 : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {s0 : X0 ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [QuasiCompact sY]
    (hY : IsNormalVariety ℂ sY) (h0 : IsNormalVariety ℂ s0) (y : Y ⟶ X0) (hys : y ≫ s0 = sY)
    (U : X0.Opens) [IsLocallyNoetherian U.toScheme] [IsNormal U.toScheme]
    [IsLocallyNoetherian (y ⁻¹ᵁ U).toScheme] [IsNormal (y ⁻¹ᵁ U).toScheme]
    {D : RDivisor Y} (hD : IsCartierCombination D) {M : RDivisor U.toScheme}
    (hM : IsRCartierPullback (y ∣_ U) M (DivisorWithCoeffs.restrictOpen (y ⁻¹ᵁ U) D))
    (C : ProperCurve sY) (hC : C.IsContractedBy y) (hCU : y C.point ∈ U) {x : ℝ}
    (hx : HasIntersectionNumber sY D C x) : x = 0 := by
  var_inst hY sY
  var_inst h0 s0
  have hCV : closure ({C.point} : Set Y) ⊆ ((y ⁻¹ᵁ U : Y.Opens) : Set Y) := fun z hz => by
    change y z ∈ U
    rw [hC z hz]
    exact hCU
  haveI : Nonempty (y ⁻¹ᵁ U) := ⟨⟨C.point, hCV (subset_closure rfl)⟩⟩
  haveI : Nonempty U := ⟨⟨y C.point, hCU⟩⟩
  have hVv : IsNormalVariety ℂ ((y ⁻¹ᵁ U).ι ≫ sY) := hY.restrictOpen (y ⁻¹ᵁ U)
  have hUv : IsNormalVariety ℂ (U.ι ≫ s0) := h0.restrictOpen U
  var_inst hVv ((y ⁻¹ᵁ U).ι ≫ sY)
  var_inst hUv (U.ι ≫ s0)
  haveI : IsDominant (y ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  obtain ⟨CV, hCVpt⟩ := MMP.Threefold.Resolution.exists_properCurve_of_closure_subset ℂ
    (y ⁻¹ᵁ U) C hCV
  have hcomm : (y ∣_ U) ≫ U.ι ≫ s0 = (y ⁻¹ᵁ U).ι ≫ sY := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hys]
  have hptcomm : ∀ z : (y ⁻¹ᵁ U).toScheme, U.ι ((y ∣_ U) z) = y ((y ⁻¹ᵁ U).ι z) := fun z => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hCVc : CV.IsContractedBy (y ∣_ U) := by
    intro z hz
    apply U.ι.isOpenEmbedding.injective
    rw [hptcomm, hptcomm]
    have h1 : CV.point ⤳ z := specializes_iff_mem_closure.mpr hz
    have h2 := h1.map (y ⁻¹ᵁ U).ι.continuous
    rw [hCVpt] at h2
    exact (hC _ (specializes_iff_mem_closure.mp h2)).trans (by rw [hCVpt])
  have hc := not_isProperCurve_of_isContractedBy' (sY := U.ι ≫ s0) (y ∣_ U) hcomm CV hCVc
  have h1 := hM.hasIntersectionNumber_zero hcomm CV hc
  have hpb := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (y ⁻¹ᵁ U) hD
  have h2 := hpb.hasIntersectionNumber (sW := (y ⁻¹ᵁ U).ι ≫ sY) rfl CV C hCVpt hx
  have h3 := h1.unique h2
  rw [residueFieldDegree_of_isOpenImmersion'] at h3
  simpa using h3.symm

private theorem finite_of_forall_isClosed_singleton' {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T]
    (h : ∀ x : T, IsClosed ({x} : Set T)) : Finite T := by
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := T)
  have hsub : ∀ Z ∈ irreducibleComponents T, Z.Subsingleton := by
    intro Z hZ
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hη' : closure {η} = Z := hη
    have : Z = {η} := by
      rw [← hη', (h η).closure_eq]
    rw [this]
    exact Set.subsingleton_singleton
  have hall : ∀ Z ∈ irreducibleComponents T, Z.Finite := fun Z hZ => (hsub Z hZ).finite
  have := hfin.sUnion hall
  rw [sUnion_irreducibleComponents] at this
  exact Set.finite_univ_iff.mp this

private theorem finite_of_forall_isClosed_singleton_of_isClosed {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T] {F : Set T} (hF : IsClosed F)
    (h : ∀ x ∈ F, IsClosed ({x} : Set T)) : F.Finite := by
  haveI : QuasiSober F := hF.isClosedEmbedding_subtypeVal.quasiSober
  haveI : Finite F := finite_of_forall_isClosed_singleton' (T := F) fun x => by
    have := (h x.1 x.2).preimage (continuous_subtype_val : Continuous (Subtype.val : F → T))
    convert this using 1
    ext z
    simp [Subtype.ext_iff]
  exact Set.toFinite F

/-- **A birational contraction that contracts no curve over `U` is an isomorphism over `U`.** Let
`w : T ⟶ X₀` be a proper birational morphism of normal varieties, `T` proper, such that no proper
curve of `T` meeting `w⁻¹(U)` is contracted by `w`. Then `w` is an isomorphism over `U`. -/
private theorem isIso_morphismRestrict_of_forall_not_isContractedBy
    {T X0 : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} {s0 : X0 ⟶ Spec (.of ℂ)}
    (hT : IsNormalVariety ℂ sT) [IsProper sT] (h0 : IsNormalVariety ℂ s0)
    (w : T ⟶ X0) [IsProper w] (hwb : IsBirationalMorphism w)
    (U : X0.Opens) [Nonempty U]
    (hNC : ∀ C : ProperCurve sT, C.IsContractedBy w → w C.point ∈ U → False) :
    IsIso (w ∣_ U) := by
  var_inst hT sT
  var_inst h0 s0
  haveI : IsDominant w := hwb.isDominant
  have hsurj : Function.Surjective w := by
    have h1 : Set.range w = Set.univ :=
      (w.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := w)))
    exact Set.range_eq_univ.mp h1
  haveI : Nonempty (w ⁻¹ᵁ U) := by
    obtain ⟨u⟩ := ‹Nonempty U›
    obtain ⟨t, ht⟩ := hsurj u.1
    exact ⟨⟨t, by change w t ∈ U; rw [ht]; exact u.2⟩⟩
  have hUv : IsNormalVariety ℂ (U.ι ≫ s0) := h0.restrictOpen U
  have hWv : IsNormalVariety ℂ ((w ⁻¹ᵁ U).ι ≫ sT) := hT.restrictOpen (w ⁻¹ᵁ U)
  var_inst hUv (U.ι ≫ s0)
  var_inst hWv ((w ⁻¹ᵁ U).ι ≫ sT)
  haveI : JacobsonSpace X0 := LocallyOfFiniteType.jacobsonSpace s0
  haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace sT
  haveI : IsNoetherian T := {}
  have hbU : IsBirationalMorphism (w ∣_ U) := isBirationalMorphism_morphismRestrict hwb U
  have hfin : ∀ z ∈ closedPoints U.toScheme, ((w ∣_ U) ⁻¹' {z}).Finite := by
    intro z hz
    have hzc : IsClosed ({z} : Set U.toScheme) := mem_closedPoints_iff.mp hz
    have hz' : IsClosed ({U.ι z} : Set X0) := by
      have hlc : IsLocallyClosed ({U.ι z} : Set X0) := by
        have := hzc.isLocallyClosed.image U.ι.isOpenEmbedding.isInducing
          U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
        simpa using this
      exact isClosed_singleton_of_isLocallyClosed_singleton hlc
    have hF : IsClosed (w ⁻¹' {U.ι z}) := hz'.preimage w.continuous
    have hFfin : (w ⁻¹' {U.ι z}).Finite := by
      refine finite_of_forall_isClosed_singleton_of_isClosed hF fun p hp => ?_
      by_contra hnc
      obtain ⟨p', hp'cl, hp'c⟩ := nonempty_inter_closedPoints (Z := closure ({p} : Set T))
        ⟨p, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
      have hp'c' : IsClosed ({p'} : Set T) := mem_closedPoints_iff.mp hp'c
      have hpp' : p ⤳ p' := specializes_iff_mem_closure.mpr hp'cl
      have hpne : p ∉ ({p'} : Set T) := by
        intro hmem
        apply hnc
        rw [Set.mem_singleton_iff.mp hmem]
        exact hp'c'
      obtain ⟨y, hpy, hyp', -, hy⟩ := MMP.Fourfold.exists_isProperCurve_of_specializes sT hpp'
        hp'c' (Z := {p'}) hp'c' rfl hpne
      have hyF : y ∈ w ⁻¹' {U.ι z} :=
        closure_minimal (Set.singleton_subset_iff.mpr hp) hF (specializes_iff_mem_closure.mp hpy)
      refine hNC ⟨y, hy⟩ (fun x hx => ?_) ?_
      · have hx' : x ∈ w ⁻¹' {U.ι z} := closure_minimal (Set.singleton_subset_iff.mpr hyF) hF hx
        exact (Set.mem_singleton_iff.mp hx').trans (Set.mem_singleton_iff.mp hyF).symm
      · rw [Set.mem_singleton_iff.mp hyF]
        have hm : U.ι z ∈ Set.range U.ι := ⟨z, rfl⟩
        rwa [Scheme.Opens.range_ι] at hm
    have hsub : ((w ∣_ U) ⁻¹' {z}) ⊆ (w ⁻¹ᵁ U).ι ⁻¹' (w ⁻¹' {U.ι z}) := by
      intro t ht
      change w ((w ⁻¹ᵁ U).ι t) = U.ι z
      have hc : U.ι ((w ∣_ U) t) = w ((w ⁻¹ᵁ U).ι t) := by
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      rw [← hc, Set.mem_singleton_iff.mp ht]
    exact (hFfin.preimage (((w ⁻¹ᵁ U).ι.isOpenEmbedding.injective).injOn)).subset hsub
  haveI : IsFinite (w ∣_ U) := MMP.isFinite_of_isProper_of_finite_preimage_closedPoints (w ∣_ U) hfin
  exact MMP.Mori.IsBirationalMorphism.isIso_of_isIntegralHom hbU

/-- **No curve of `T` over `U` is contracted by `w`**, provided that every curve of `Y` contracted
by `y = h ≫ w` over `U` is contracted by the proper surjection `h : Y ⟶ T`, with `Y` projective. -/
private theorem forall_not_isContractedBy_of_lift
    {Y T X0 : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sT : T ⟶ Spec (.of ℂ)}
    (hY : Mori.IsQuasiProjectiveVariety ℂ sY) [IsProper sY] (hT : Mori.IsVariety ℂ sT)
    (h : Y ⟶ T) [IsProper h] [Surjective h] (hh : h ≫ sT = sY) (w : T ⟶ X0) (U : X0.Opens)
    (hkey : ∀ C : ProperCurve sY, C.IsContractedBy (h ≫ w) → (h ≫ w) C.point ∈ U →
      C.IsContractedBy h) :
    ∀ C' : ProperCurve sT, C'.IsContractedBy w → w C'.point ∈ U → False := by
  intro C' hC' hU
  obtain ⟨c, hcdim, himg⟩ := MMP.Mori.exists_curve_image_eq_of_isProper_of_surjective hT hY h hh
    C'.dim_eq
  let C : ProperCurve sY := ⟨c, isProperCurve_of_isProper sY hcdim⟩
  have hmem : ∀ x ∈ closure ({c} : Set Y), h x ∈ closure ({C'.point} : Set T) := fun x hx =>
    himg ▸ ⟨x, hx, rfl⟩
  have hCc : C.IsContractedBy (h ≫ w) := fun x hx => by
    change w (h x) = w (h c)
    rw [hC' _ (hmem x hx), hC' _ (hmem c (subset_closure rfl))]
  have hCU : (h ≫ w) C.point ∈ U := by
    change w (h c) ∈ U
    rw [hC' _ (hmem c (subset_closure rfl))]
    exact hU
  have hch := hkey C hCc hCU
  obtain ⟨t, ht, htne⟩ := C'.exists_mem_closure_ne
  have h1 : t ∈ h '' closure ({c} : Set Y) := himg ▸ ht
  have h2 : C'.point ∈ h '' closure ({c} : Set Y) := himg ▸ subset_closure rfl
  obtain ⟨x1, hx1, hx1e⟩ := h1
  obtain ⟨x2, hx2, hx2e⟩ := h2
  exact htne (by rw [← hx1e, ← hx2e, hch x1 hx1, hch x2 hx2])

private theorem mapPrimeDivisors_apply_eq_zero' {X Y : Scheme.{0}} {R : Type*} [AddCommMonoid R]
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {Q : Mori.PrimeDivisor Y}
    (h : ∀ E, φ E ≠ some Q) (D : DivisorWithCoeffs R X) :
    (DivisorWithCoeffs.mapPrimeDivisors φ D) Q = 0 := by
  classical
  simp only [DivisorWithCoeffs.mapPrimeDivisors, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun E _ => ?_
  rcases hφ : φ E with _ | Q'
  · simp
  · have hne : Q' ≠ Q := fun hQ => h E (hφ.trans (congrArg some hQ))
    simp [Finsupp.single_apply, hne]

/-- The coefficient of the closure of a divisor along the closure of a prime divisor. -/
private theorem coeff_closure_of_genericPoint_eq {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P' : Mori.PrimeDivisor X} {P : Mori.PrimeDivisor Y}
    (h : j P'.genericPoint = P.genericPoint) : (DivisorWithCoeffs.closure j D) P = D P' := by
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P' P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E' P).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (j.isOpenEmbedding.injective (h'.trans h.symm))

/-- The closure of a divisor has coefficient zero along a prime divisor missing the image. -/
private theorem coeff_closure_eq_zero {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P : Mori.PrimeDivisor Y}
    (h : ∀ P' : Mori.PrimeDivisor X, j P'.genericPoint ≠ P.genericPoint) :
    (DivisorWithCoeffs.closure j D) P = 0 :=
  mapPrimeDivisors_apply_eq_zero' (fun E hE => h E
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E P).1 hE)) D

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective {X Y Z : Scheme.{0}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  have hsurj : Function.Surjective g := by
    have h1 : Set.range g = Set.univ :=
      (g.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := g)))
    exact Set.range_eq_univ.mp h1
  haveI : Surjective g := ⟨hsurj⟩
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := isBirational_of_isIso_stalkMap_genericPoint g
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- If `h ≫ w` is birational and `h` is a dominant proper morphism of integral schemes, then
`h` and `w` are birational. -/
private theorem isBirationalMorphism_of_comp_birational {Y T X0 : Scheme.{0}} [IsIntegral Y]
    [IsIntegral T] [IsIntegral X0] (h : Y ⟶ T) (w : T ⟶ X0) [LocallyOfFiniteType h] [IsProper h]
    [LocallyOfFiniteType w] [IsProper w] [IsDominant h] (hy : IsBirationalMorphism (h ≫ w)) :
    IsBirationalMorphism h ∧ IsBirationalMorphism w := by
  haveI := hy.isDominant
  haveI : IsDominant w := IsDominant.of_comp h w
  have hbij : Function.Bijective (functionFieldMap h) := by
    refine ⟨(functionFieldMap h).injective, fun s => ?_⟩
    obtain ⟨z, hz⟩ := hy.functionFieldMap_bijective.2 s
    refine ⟨functionFieldMap w z, ?_⟩
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
    exact hz
  have hh := isBirationalMorphism_of_functionFieldMap_bijective (X := X0) h hbij
  exact ⟨hh, hh.of_comp hy⟩

/-- **A pull-back plus principal divisors is a pull-back.** If `gH` is a pull-back of `H` along a
birational morphism `h : Y ⟶ T` and `D - gH` is a real combination of principal divisors, then
`D` is a pull-back along `h`. -/
private theorem exists_isRCartierPullback_of_sub_principal {Y T : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] (h : Y ⟶ T)
    (hb : IsBirationalMorphism h) {H : RDivisor T} {gH D : RDivisor Y}
    (hpb : IsRCartierPullback h H gH) {m : ℕ} (s : Fin m → ℝ)
    (φ : Fin m → (RationalFunctions Y)ˣ)
    (hD : D - gH = ∑ i, s i • Divisor.toRDivisor (principalDivisor (φ i))) :
    ∃ D' : RDivisor T, IsRCartierPullback h D' D := by
  classical
  haveI : IsDominant h := hb.isDominant
  obtain ⟨m₀, r, L, L', hL, hH, hpbj, hgH⟩ := hpb
  choose ψ hψ hψφ using fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hb (φ i)
  refine ⟨∑ j, r j • Divisor.toRDivisor (L j) +
    ∑ i, s i • Divisor.toRDivisor (principalDivisor (ψ i)), m₀ + m, Fin.append r s,
    Fin.append L (fun i => principalDivisor (ψ i)),
    Fin.append L' (fun i => principalDivisor (φ i)),
    fun j => Fin.addCases (motive := fun j => (Fin.append L (fun i => principalDivisor (ψ i)) j).IsCartier)
      (fun i => by simpa using hL i)
      (fun i => by simpa using Divisor.isCartier_principalDivisor (ψ i)) j, ?_,
    fun j => Fin.addCases (motive := fun j => ∃ hB : ∀ Z : irreducibleComponents Y,
        h (componentGenericPoint Y Z) ∉
          (Fin.append L (fun i => principalDivisor (ψ i)) j).supp,
        (Fin.append L (fun i => principalDivisor (ψ i)) j).IsPullback h hB
          (Fin.append L' (fun i => principalDivisor (φ i)) j))
      (fun i => by simpa using hpbj i)
      (fun i => by
        simpa using (⟨hψ i, by
          rw [← hψφ i]
          exact Divisor.isPullback_principalDivisor (ψ i) (hψ i)⟩ :
          ∃ hB : ∀ Z : irreducibleComponents Y, h (componentGenericPoint Y Z) ∉
              (principalDivisor (ψ i)).supp,
            (principalDivisor (ψ i)).IsPullback h hB (principalDivisor (φ i)))) j, ?_⟩
  · simp [Fin.sum_univ_add]
  · have : D = gH + ∑ i, s i • Divisor.toRDivisor (principalDivisor (φ i)) := by
      rw [← hD]; abel
    rw [this, hgH]
    simp [Fin.sum_univ_add]

/-- **Klt transports along an isomorphism.** -/
private theorem isKawamataLogTerminal_of_isIso {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    (e : X ⟶ Z) [IsIso e] (hes : e ≫ sZ = sX) (hZ : IsNormalVariety ℂ sZ) {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ) :
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor e.toRationalMap K)
      (Mori.RationalMap.transformDivisor e.toRationalMap Δ) := by
  have hc : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.1
  haveI : IsDominant e := inferInstance
  haveI : IsDominant (inv e) := inferInstance
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv e) hc
  have hGc : IsCartierCombination G := hG.isCartierCombination_pullback
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback e hGc
  have h1 := IsRCartierPullback.comp hG hG'
  rw [IsIso.hom_inv_id] at h1
  obtain ⟨m, r, L, hL, hKΔ⟩ := hc
  have hKΔ' : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hKΔ
  have h2 := isRCartierPullback_id' hL hKΔ'
  obtain rfl := IsRCartierPullback.eq (𝟙 X) h1 h2
  exact isKawamataLogTerminal_transformDivisor_of_isRCartierPullback (π := e) (πZ := 𝟙 Z)
    (isProjective_of_isIso' e) (AlgebraicGeometry.isProjective_id Z) e hes
    (isProjective_of_isIso' e) (isBirationalMorphism_of_isIso e) (Category.comp_id e) hΔ hZ hG'

/-- A presentation of `div(ω) + B`, coefficientwise, is a presentation as `ℝ`-divisors. -/
private theorem toRDivisor_add_eq_sum_of_coeff {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {B : RDivisor X}
    {ω : RationalPluriForms sX n 1} {m : ℕ} {r : Fin m → ℝ} {C : Fin m → Divisor X}
    (h : ∀ Γ : MMP.Mori.PrimeDivisor X, (Γ.ordForm ω : ℝ) + B.coeff Γ = ∑ i, r i * (C i).coeff Γ) :
    Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (C j) := by
  ext Γ
  have := h Γ
  change (Divisor.toRDivisor (divisorOfForm ω) + B).coeff Γ =
    (∑ j, r j • Divisor.toRDivisor (C j)).coeff Γ
  rw [coeff_sum_smul_toRDivisor, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    coeff_divisorOfForm]
  exact this

/-- A log discrepancy `a` of a proper model `E` gives the discrepancy `a - 1` of its valuation,
computed with any canonical divisor `K` for which `K + B` is `ℝ`-Cartier. -/
private theorem isDiscrepancy_of_isLogDiscrepancy {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety ℂ sX)
    {n n' : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {B : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor K + B)) {E : ProperDivisorOver ℂ sX} {a : ℝ}
    (h : MMP.Intersection.IsLogDiscrepancy sX n' B E.toDivisorOver a) :
    IsDiscrepancy sX n K B E.valuation (a - 1) := by
  have hn := hK.topologicalKrullDim_eq
  obtain ⟨-, -, ω', hω0', ⟨K', hK', hK'ω⟩, m', r', C, C', hCc, hsum', hpb, ha⟩ := h
  obtain rfl : n = n' := by
    have h' := hK'.topologicalKrullDim_eq
    rw [hn] at h'
    exact_mod_cast h'
  have hw' : IsDiscrepancyWith sX n B ω' r' C E (a - 1) :=
    ⟨hX, hn, hω0', hCc, toRDivisor_add_eq_sum_of_coeff hsum', C', hpb, by linarith⟩
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  obtain ⟨m, r, L, hLc, hsum⟩ := hKB
  have hsum₁ : Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  obtain ⟨c, hc⟩ := MMP.Flips.exists_isDiscrepancyWith_of_isCartier hX hn hω0 hLc hsum₁ E
  rw [← hc.eq hw' rfl]
  exact ⟨hK, ⟨m, r, L, hLc, hsum⟩, E.hasNonemptyCenter, E, ω, m, r, L, rfl, rfl, hc⟩

/-- A klt pair in the sense of *Flips and abundance* is a real klt pair. -/
private theorem isRealKltPair_of_isKawamataLogTerminal' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {B : RDivisor X} (h : IsKawamataLogTerminal sX n K B) :
    MMP.Fourfold.IsRealKltPair sX B := by
  obtain ⟨hlv, hK, hKB, hpos⟩ := h
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  refine ⟨hX, fun P => ?_, ⟨n, K, hK, ?_⟩, fun n' E a ha => ?_⟩
  · obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
    obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
    have hP := isDiscrepancy_divisorialValuation hX ω hω0 hK hKB P
    have := hpos _ hP.2.2.1 _ ⟨_, hP, rfl⟩
    linarith
  · obtain ⟨m, r, L, hLc, hsum⟩ := hKB
    refine ⟨m, r, L, hLc, fun Γ => ?_⟩
    have hsum' : Divisor.toRDivisor K + B = ∑ j, r j • Divisor.toRDivisor (L j) := by
      simpa only [toRDivisor_eq_mapCoeffs] using hsum
    have := congrArg (fun D : RDivisor X => D.coeff Γ) hsum'
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at this
    rw [← this]
    rfl
  · let E₀ : ProperDivisorOver ℂ sX := ⟨E, ha.2.1⟩
    have hd := isDiscrepancy_of_isLogDiscrepancy hX hK hKB (E := E₀) ha
    have := hpos _ E₀.hasNonemptyCenter _ ⟨_, hd, rfl⟩
    linarith

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := isSeparated_terminal_of' $hX))

/-- A prime divisor lying over a prime divisor is a strict transform. -/
private theorem coeff_birationalInverseTransform_of_map_eq' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = D P := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal_of' hZ
  have h1 := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZ.1 hf h
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h1 (fun Q' hQ' => ?_) D
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h1))

/-- A prime divisor not lying over a prime divisor has no coefficient in a strict transform. -/
private theorem coeff_birationalInverseTransform_of_forall_ne' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z}
    (h : ∀ P : Mori.PrimeDivisor X, f Q.genericPoint ≠ P.genericPoint)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = 0 := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal_of' hZ
  refine mapPrimeDivisors_apply_eq_zero' (fun P hP => h P ?_) D
  exact map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP

/-- **The boundary of the contracted model is the closure of the boundary.** -/
private theorem transformDivisor_birationalInverseTransform_eq_closure
    {X Y T X0 : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sT : T ⟶ Spec (.of ℂ)}
    {s0 : X0 ⟶ Spec (.of ℂ)} [IsReduced X]
    (hYv : IsNormalVariety ℂ sY) (hTv : IsNormalVariety ℂ sT) (hX0v : IsNormalVariety ℂ s0)
    (hc : Y ⟶ T) (w : T ⟶ X0) (y : Y ⟶ X0) (hgw : hc ≫ w = y) (hys : y ≫ s0 = sY)
    (hcs : hc ≫ sT = sY) [IsProper hc] [IsProper y]
    (hcb : IsBirationalMorphism hc) (hyb : IsBirationalMorphism y)
    (j0 : X ⟶ X0) [IsOpenImmersion j0] (j : X ⟶ T) [IsOpenImmersion j] (hjw : j ≫ w = j0)
    (hrange : ∀ t : T, w t ∈ Set.range j0 → t ∈ Set.range j) (Δ : RDivisor X) :
    Mori.RationalMap.transformDivisor hc.toRationalMap
        (birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ)) =
      DivisorWithCoeffs.closure j Δ := by
  classical
  var_inst hYv sY
  var_inst hTv sT
  var_inst hX0v s0
  have hYT : IsNormalVariety ℂ (hc ≫ sT) := by rw [hcs]; exact hYv
  have hYX0 : IsNormalVariety ℂ (y ≫ s0) := by rw [hys]; exact hYv
  refine Finsupp.ext fun P => ?_
  obtain ⟨Q, hQη, -, hQc⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hTv hYT hcb P
  change (Mori.RationalMap.transformDivisor hc.toRationalMap _) P = _
  rw [hQc]
  have hyQ : y Q.genericPoint = w P.genericPoint := by
    rw [← hgw, Scheme.Hom.comp_apply, hQη]
  by_cases hA : ∃ P' : Mori.PrimeDivisor X, j P'.genericPoint = P.genericPoint
  · obtain ⟨P', hP'⟩ := hA
    rw [coeff_closure_of_genericPoint_eq j Δ hP']
    set R := OpenWeilRestriction.primeDivisorMap j0 P' with hR
    have hRη : R.genericPoint = j0 P'.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap j0 P'
    have hyR : y Q.genericPoint = R.genericPoint := by
      rw [hyQ, ← hP', hRη, ← hjw, Scheme.Hom.comp_apply]
    change (birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ)) Q = _
    rw [coeff_birationalInverseTransform_of_map_eq' hX0v hYX0 hyb hyR,
      coeff_closure_of_genericPoint_eq j0 Δ hRη.symm]
  · push Not at hA
    rw [coeff_closure_eq_zero j Δ hA]
    change (birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ)) Q = 0
    by_cases hB : ∃ R : Mori.PrimeDivisor X0, y Q.genericPoint = R.genericPoint
    · obtain ⟨R, hR⟩ := hB
      rw [coeff_birationalInverseTransform_of_map_eq' hX0v hYX0 hyb hR]
      refine coeff_closure_eq_zero j0 Δ fun P'' hP'' => ?_
      have hmem : w P.genericPoint ∈ Set.range j0 := ⟨P''.genericPoint, by rw [hP'', ← hR, hyQ]⟩
      obtain ⟨P', hP'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff j P).2
        (hrange _ hmem)
      exact hA P' (by rw [← hP']; exact (OpenWeilRestriction.genericPoint_primeDivisorMap j P').symm)
    · push Not at hB
      exact coeff_birationalInverseTransform_of_forall_ne' hX0v hYX0 hyb hB _

/-- The restriction to `j₀(X)` of the closure of a divisor is its push-forward along the
isomorphism `X ⟶ j₀(X)`. -/
private theorem restrictOpen_closure_eq_transformDivisor {X X0 : Scheme.{0}} [IsReduced X]
    [IsSeparated (X0 ↘ ⊤_ Scheme)] [IsSeparated (X0 ↘ ⊤_ Scheme)] (j0 : X ⟶ X0)
    [IsOpenImmersion j0] (U0 : X0.Opens) [IsSeparated (U0.toScheme ↘ ⊤_ Scheme)]
    (e : X ⟶ U0.toScheme) [IsIso e] (he : e ≫ U0.ι = j0) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D) =
      Mori.RationalMap.transformDivisor e.toRationalMap D := by
  refine Finsupp.ext fun P' => ?_
  change (DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D)).coeff P' =
    (DivisorWithCoeffs.closure e D) P'
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  set Q := OpenWeilRestriction.primeDivisorMap (inv e) P' with hQ
  have hQη : Q.genericPoint = (inv e) P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap (inv e) P'
  have heQ : e Q.genericPoint = P'.genericPoint := by
    rw [hQη, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hPη : (OpenWeilRestriction.primeDivisorMap U0.ι P').genericPoint = U0.ι P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap U0.ι P'
  rw [coeff_closure_of_genericPoint_eq e D heQ]
  exact coeff_closure_of_genericPoint_eq j0 D (P' := Q)
    (P := OpenWeilRestriction.primeDivisorMap U0.ι P')
    (Eq.trans (by rw [← he, Scheme.Hom.comp_apply, heQ]) hPη.symm)

/-- A klt pair for one canonical divisor is klt for any other canonical divisor. -/
private theorem isKawamataLogTerminal_of_isCanonicalDivisor {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {n : ℕ} {K K' : Divisor X}
    {D : RDivisor X} (hK : K.IsCanonicalDivisor sX n) (hK' : K'.IsCanonicalDivisor sX n)
    (h : IsKawamataLogTerminal sX n K D) : IsKawamataLogTerminal sX n K' D := by
  obtain ⟨ω', hω0', hω'⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK'
  have e' : divisorOfForm ω' = K' := DivisorWithCoeffs.ext' hω'
  have hlin := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK (m := 1) hω0'
  rw [e', one_smul] at hlin
  obtain ⟨χ, hχ⟩ := hlin
  obtain ⟨m, r, L, hLc, hsum⟩ := h.2.2.1
  have hsum' : Divisor.toRDivisor K + D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  have hK'eq : K' = K + principalDivisor χ := by rw [← hχ]; abel
  have hc : IsCartierCombination (Divisor.toRDivisor K' + D) := by
    refine ⟨m + 1, Fin.cons 1 r, Fin.cons (principalDivisor χ) L, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor χ
      · simpa using hLc i
    · have : Divisor.toRDivisor K' + D = ∑ j : Fin (m + 1),
          (Fin.cons (1 : ℝ) r : Fin (m + 1) → ℝ) j •
            Divisor.toRDivisor ((Fin.cons (principalDivisor χ) L : Fin (m + 1) → Divisor X) j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
        rw [← hsum', hK'eq, map_add]
        abel
      simpa only [toRDivisor_eq_mapCoeffs] using this
  exact ⟨h.1, hK', hc, fun F hF b hb => h.2.2.2 F hF b (hb.of_isCanonicalDivisor hK h.2.2.1)⟩

end Aux

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := isSeparated_terminal_of' $hX))

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    [IsDominant f] : Function.Surjective f := by
  have h1 : Set.range f = Set.univ :=
    (f.isClosedMap.isClosed_range.closure_eq).symm.trans
      (DenseRange.closure_range (IsDominant.denseRange (f := f)))
  exact Set.range_eq_univ.mp h1

/-- **Klt compactification.** Assume `ExistenceOfLogTerminalModels n`. Let `U` be a normal
quasi-projective complex variety, `π : X ⟶ U` a projective morphism over `ℂ` and `(X, Δ)` a klt
pair of dimension `n` (with canonical divisor `K`). Then there are a normal projective variety `Ū`
with an open immersion `ι : U ⟶ Ū` over `ℂ`, a normal projective variety `X̄` with a projective
morphism `π̄ : X̄ ⟶ Ū` over `ℂ` and an open immersion `j : X ⟶ X̄` with `j ≫ π̄ = π ≫ ι` and
`j(X) = π̄⁻¹(ι(U))`, such that `(X̄, Δ̄)` is klt for some canonical divisor of `X̄`, where `Δ̄` is
the closure of `Δ` in `X̄`. -/
@[mmp "thm_bqp_klt_compactification"]
public theorem ExistenceOfLogTerminalModels.exists_kltCompactification {n : ℕ}
    (hC : ExistenceOfLogTerminalModels n)
    {U : Scheme.{0}} (sU : U ⟶ Spec (.of ℂ)) [IsNormal U]
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    (π : X ⟶ U) (hπ : IsGrothendieckProjective π) (hπs : π ≫ sU = sX)
    (K : Divisor X) (Δ : RDivisor X) (hΔ : IsKawamataLogTerminal sX n K Δ) :
    ∃ (Ubar : Scheme.{0}) (sUbar : Ubar ⟶ Spec (.of ℂ)) (ι : U ⟶ Ubar) (_ : IsOpenImmersion ι),
      IsNormalVariety ℂ sUbar ∧ Mori.IsProjectiveVariety ℂ sUbar ∧ ι ≫ sUbar = sU ∧
      ∃ (Xbar : Scheme.{0}) (_ : IsIntegral Xbar) (_ : IsLocallyNoetherian Xbar)
        (_ : IsNormal Xbar) (_ : CompactSpace Xbar) (sXbar : Xbar ⟶ Spec (.of ℂ))
        (_ : LocallyOfFiniteType sXbar) (πbar : Xbar ⟶ Ubar) (j : X ⟶ Xbar)
        (_ : IsOpenImmersion j),
        IsNormalVariety ℂ sXbar ∧ Mori.IsProjectiveVariety ℂ sXbar ∧
        IsGrothendieckProjective πbar ∧ πbar ≫ sUbar = sXbar ∧
        j ≫ πbar = π ≫ ι ∧ j.opensRange = πbar ⁻¹ᵁ ι.opensRange ∧
        ∃ Kbar : Divisor Xbar,
          IsKawamataLogTerminal sXbar n Kbar (DivisorWithCoeffs.closure j Δ) := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ.1.isNormalVariety
  obtain ⟨Ubar, sUbar, ι, hUbN, hUbP, hιo, hιs⟩ :=
    MMP.exists_normal_projective_compactification sU hU
  haveI := hιo
  obtain ⟨X0, π0, j0, hj0, hX0N, hX0P, hπ0, hj0π, hrange⟩ :=
    IsGrothendieckProjective.exists_normal_projective_compactification hUbP ι hπ
  haveI := hj0
  haveI := hX0N
  var_inst hUbN sUbar
  have hX0v : IsNormalVariety ℂ (π0 ≫ sUbar) :=
    ⟨((Mori.isProjectiveVariety_iff ℂ _).1 hX0P).1, hX0N⟩
  set s0 : X0 ⟶ Spec (.of ℂ) := π0 ≫ sUbar with hs0
  var_inst hX0v s0
  haveI : IsProper s0 := isProper_of_isProjectiveMorphism _ hX0P.isProjective
  let U0 : X0.Opens := j0.opensRange
  haveI hne : Nonempty U0 := ⟨⟨j0 (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩
  let e : X ⟶ U0.toScheme := j0.isoOpensRange.hom
  haveI : IsIso e := inferInstance
  have he : e ≫ U0.ι = j0 := Scheme.Hom.isoOpensRange_hom_ι j0
  have hU0v : IsNormalVariety ℂ (U0.ι ≫ s0) := hX0v.restrictOpen U0
  var_inst hU0v (U0.ι ≫ s0)
  have hes : e ≫ U0.ι ≫ s0 = sX := by
    rw [← Category.assoc, he, hs0, ← Category.assoc, hj0π, Category.assoc, hιs, hπs]
  have hkltU := isKawamataLogTerminal_of_isIso e hes hU0v hΔ
  have hdimU : topologicalKrullDim U0.toScheme = n := hkltU.2.1.topologicalKrullDim_eq
  have hdim0 : topologicalKrullDim X0 = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq hX0v U0).symm.trans hdimU
  obtain ⟨K0, hK0⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety s0 hX0v hdim0
  have hK0U : Divisor.IsCanonicalDivisor (U0.ι ≫ s0) n (K0.restrictOpen U0) :=
    Divisor.IsCanonicalDivisor.restrictOpen hX0v hK0 U0
  set Δ0 : RDivisor X0 := DivisorWithCoeffs.closure j0 Δ with hΔ0
  have hΔ0U : DivisorWithCoeffs.restrictOpen U0 Δ0 =
      Mori.RationalMap.transformDivisor e.toRationalMap Δ :=
    restrictOpen_closure_eq_transformDivisor j0 U0 e he Δ
  have hkltU' : IsKawamataLogTerminal (U0.ι ≫ s0) n (K0.restrictOpen U0)
      (Δ0.restrictOpen U0) := by
    rw [hΔ0U]
    exact isKawamataLogTerminal_of_isCanonicalDivisor hU0v hkltU.2.1 hK0U hkltU
  have hΔU : ∀ P : Mori.PrimeDivisor X0, Δ0.coeff P ≠ 0 → P.genericPoint ∈ U0 := by
    intro P hP
    by_contra hn
    apply hP
    refine coeff_closure_eq_zero j0 Δ fun P' hP' => hn ?_
    rw [← hP']
    exact ⟨P'.genericPoint, rfl⟩
  obtain ⟨Y, hYI, hYLN, hYN, hYC, sY, hYLF, y, hys, hYp, hYQ, hyp, hyb, KY, Γ, hKYy, hkltY,
    hnefY, hΓ, hmaps, hpbY⟩ :=
    ExistenceOfLogTerminalModels.exists_isQFactorial_crepant_model hC s0 hX0P U0 K0 hK0 Δ0 hΔU
      hkltU'
  haveI := hYI
  haveI := hYLN
  haveI := hYN
  haveI := hYC
  haveI := hYLF
  have hYv : IsNormalVariety ℂ sY := hkltY.1.isNormalVariety
  haveI : QuasiCompact sY := hYv.1.toQuasiCompact
  haveI : IsProper sY := isProper_of_isProjectiveMorphism _ hYp.isProjective
  haveI : IsProper y := hyp.isProper
  haveI : IsDominant y := hyb.isDominant
  have hbig : (0 : QDivisor Y).IsRelativelyBig y :=
    Mori.QDivisor.isRelativelyBig_zero_of_isBirationalMorphism sY s0 hYp hX0P y hys hyb
  have hΓnn : ∀ P, 0 ≤ Γ.coeff P := fun P => (hkltY.1.isBoundary P).1
  obtain ⟨T, hTI, hTLN, hTN, hTC, sT, hc, w, H, hTp, hcon, hcw, hHamp, ⟨gH, hgH, m1, r1, φ1, hφ1⟩,
    a, ha, hdeg⟩ :=
    MMP.Fourfold.exists_isContraction_of_isRelativelyNef_of_isRelativelyBig sY s0 y hys hYp hYQ
      hX0P n KY hkltY.2.1 Γ hΓnn (isRealKltPair_of_isKawamataLogTerminal' hkltY) 0
      (fun P => by simp) (fun P => by simpa using hΓnn P) hbig hnefY
  haveI := hTI
  haveI := hTLN
  haveI := hTN
  haveI := hTC
  have hTv : IsNormalVariety ℂ sT := hcon.isNormalVariety_target
  var_inst hTv sT
  haveI : IsProper sT := isProper_of_isProjectiveMorphism _ hTp.isProjective
  have hcproj : IsGrothendieckProjective hc := hcon.isProjectiveMorphism.isProjective
  haveI : IsProper hc := hcproj.isProper
  haveI : IsDominant hc := ⟨hcon.surjective.denseRange⟩
  haveI : Surjective hc := ⟨hcon.surjective⟩
  haveI : LocallyOfFiniteType hc := by
    have h1 : LocallyOfFiniteType (hc ≫ sT) := by rw [hcon.comp_eq]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := hc) (g := sT) h1
  have hws : w ≫ s0 = sT := ext_of_isDominant hc (by
    rw [← Category.assoc, hcw, hys, hcon.comp_eq])
  haveI : LocallyOfFiniteType w := by
    have h1 : LocallyOfFiniteType (w ≫ s0) := by rw [hws]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := w) (g := s0) h1
  haveI : IsProper w := by
    haveI : IsProper (w ≫ s0) := by rw [hws]; infer_instance
    exact IsProper.of_comp w s0
  obtain ⟨hcb, hwb⟩ := isBirationalMorphism_of_comp_birational hc w (by rw [hcw]; exact hyb)
  have hwproj : IsGrothendieckProjective w :=
    (IsProjectiveMorphism.of_comp w s0 (by rw [hws]; exact hTp.isProjective)).isProjective
  have hysurj : Function.Surjective y := surjective_of_isProper_of_isDominant y
  haveI : Nonempty (y ⁻¹ᵁ U0) := by
    obtain ⟨u⟩ := hne
    obtain ⟨t, ht⟩ := hysurj u.1
    exact ⟨⟨t, by change y t ∈ U0; rw [ht]; exact u.2⟩⟩
  have hVv : IsNormalVariety ℂ ((y ⁻¹ᵁ U0).ι ≫ sY) := hYv.restrictOpen (y ⁻¹ᵁ U0)
  var_inst hVv ((y ⁻¹ᵁ U0).ι ≫ sY)
  have hD : IsCartierCombination (Divisor.toRDivisor KY + Γ) := hkltY.2.2.1
  have hkey : ∀ C : ProperCurve sY, C.IsContractedBy (hc ≫ w) → (hc ≫ w) C.point ∈ U0 →
      C.IsContractedBy hc := by
    intro C hCc hCU
    rw [hcw] at hCc hCU
    obtain ⟨x, hx⟩ := hD.exists_hasIntersectionNumber C
    have hx0 : x = 0 :=
      intNum_eq_zero_of_isRCartierPullback_restrict hYv hX0v y hys U0 hD hpbY C hCc hCU hx
    obtain ⟨m, r, L, hx'⟩ := hx
    exact ((hdeg C hCc m r L x hx').2).1 hx0
  have hNC := forall_not_isContractedBy_of_lift (IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY)
    hTv.1 hc hcon.comp_eq w U0 hkey
  haveI hiso : IsIso (w ∣_ U0) :=
    isIso_morphismRestrict_of_forall_not_isContractedBy hTv hX0v w hwb U0 hNC
  let W : T.Opens := w ⁻¹ᵁ U0
  let j : X ⟶ T := e ≫ inv (w ∣_ U0) ≫ W.ι
  haveI hjo : IsOpenImmersion j := inferInstance
  have hWw : W.ι ≫ w = (w ∣_ U0) ≫ U0.ι := (morphismRestrict_ι w U0).symm
  have hjw : j ≫ w = j0 := by
    calc j ≫ w = e ≫ inv (w ∣_ U0) ≫ (W.ι ≫ w) := by simp only [j, Category.assoc]
      _ = e ≫ U0.ι := by rw [hWw, IsIso.inv_hom_id_assoc]
      _ = j0 := he
  have hrj : ∀ t : T, w t ∈ Set.range j0 → t ∈ Set.range j := by
    rintro t ⟨x, hx⟩
    have htW : t ∈ (W : Set T) := by
      change w t ∈ (U0 : Set X0)
      rw [← hx]
      exact ⟨x, rfl⟩
    obtain ⟨t', rfl⟩ : t ∈ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    refine ⟨x, ?_⟩
    have h1 : U0.ι ((w ∣_ U0) t') = U0.ι (e x) := by
      rw [← Scheme.Hom.comp_apply, ← hWw, Scheme.Hom.comp_apply, ← hx, ← he,
        Scheme.Hom.comp_apply]
    have h2 : (w ∣_ U0) t' = e x := U0.ι.isOpenEmbedding.injective h1
    have h3 : (inv (w ∣_ U0)) ((w ∣_ U0) t') = t' := by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      rfl
    change W.ι (inv (w ∣_ U0) (e x)) = _
    rw [← h2, h3]
  have hrange' : j.opensRange = (w ≫ π0) ⁻¹ᵁ ι.opensRange := by
    ext t
    have h1 : t ∈ j.opensRange ↔ w t ∈ Set.range j0 :=
      ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hjw, Scheme.Hom.comp_apply, hx]⟩, hrj t⟩
    have h2 : w t ∈ j0.opensRange ↔ w t ∈ (π0 ⁻¹ᵁ ι.opensRange) := by rw [hrange]
    exact h1.trans h2
  have hjπ : j ≫ w ≫ π0 = π ≫ ι := by rw [← Category.assoc, hjw, hj0π]
  have hπbar : IsGrothendieckProjective (w ≫ π0) := MMP.isProjective_comp hwproj hπ0
  have hπbs : (w ≫ π0) ≫ sUbar = sT := by rw [Category.assoc]; exact hws
  obtain ⟨D', hD'⟩ := exists_isRCartierPullback_of_sub_principal hc hcb hgH r1 φ1 hφ1
  have hkltT := isKawamataLogTerminal_transformDivisor_of_isRCartierPullback (π := y) (πZ := w)
    hyp hwproj hc hcon.comp_eq hcproj hcb hcw hkltY hTv hD'
  have hΓeq : Mori.RationalMap.transformDivisor hc.toRationalMap Γ =
      DivisorWithCoeffs.closure j Δ := by
    rw [hΓ]
    exact transformDivisor_birationalInverseTransform_eq_closure hYv hTv hX0v hc w y hcw hys
      hcon.comp_eq hcb hyb j0 j hjw hrj Δ
  rw [hΓeq] at hkltT
  exact ⟨Ubar, sUbar, ι, hιo, hUbN, hUbP, hιs, T, hTI, hTLN, hTN, hTC, sT, inferInstance,
    w ≫ π0, j, hjo, hTv, hTp, hπbar, hπbs, hjπ, hrange', _, hkltT⟩

end MMP.BCHM
