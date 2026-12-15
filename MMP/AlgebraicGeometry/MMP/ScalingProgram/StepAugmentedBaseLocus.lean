module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepAmpleDecomposition
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDiscrepancyMonotone
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepIsoNearNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreTransport
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreExistsProper
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionTrdeg
public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelComparison

/-!
# The augmented base locus across a step of the minimal model program

Let `φ : X ⤏ Y` be a step of the `(K_X + Δ)`-minimal model program over `U`, with structure
morphism `fY ≫ πZ : Y ⟶ U`, and let `A` be an `ℝ`-divisor on `X` which is big over `U` and such
that the augmented base locus `𝐁₊(A/U)` contains no non-klt centre of `(X, Δ)`. Then
`𝐁₊(φ_* A/U)` contains no non-klt centre of `(Y, φ_* Δ)`.

A non-klt centre `W'` of `(Y, φ_* Δ)` is the centre of a divisor `ν` with `a_ℓ(ν, Y, φ_* Δ) ≤ 0`;
the step does not decrease log discrepancies, so the centre `T` of `ν` on `X` is a non-klt centre
of `(X, Δ)`, and `φ` is a local isomorphism at the generic point of `T`, which it sends to the
generic point of `W'`. Writing `φ_* A ∼_{ℝ,U} H + φ_* D` with `H` ample over `U` and `D ≥ 0` not
containing `T`, the effective divisor `φ_* D` does not contain `W'`, and
`𝐁₊(φ_* A/U) ⊆ 𝐁((φ_* A - H)/U) ⊆ Supp φ_* D`.

## Main results

* `IsMMPStep.not_subset_augmentedBaseLocusOver`: no non-klt centre of `(Y, φ_* Δ)` is contained
  in `𝐁₊(φ_* A/U)`.

## Implementation notes

[BCHM] assumes that `K_Y + φ_* Δ` is `ℝ`-Cartier. Here a non-klt centre of `(Y, φ_* Δ)`
(`IsNonKltCentre`) is by definition a centre of a log pair `(Y, φ_* Δ)`, with its log
discrepancy computed for a canonical divisor `K_Y` with `K_Y + φ_* Δ` `ℝ`-Cartier, so this
assumption is part of the conclusion's premise and is not repeated. As in [BCHM], the base field
is `ℂ`: the comparison of log discrepancies on `X` and `Y` at a non-klt centre and the ample
decomposition of `φ_* A` both pass through a common resolution of `X` and `Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori

section Aux

/-- `ℝ`-linear equivalence over `U` is symmetric up to an identity between differences. -/
private theorem rLinearlyEquivalentOver_of_sub_eq_aux {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {A B C D : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : C - D = B - A) :
    RDivisor.RLinearlyEquivalentOver π C D := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [e, ← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- A point of `Y` outside the support of `φ_* D` is detected on `X` through a local isomorphism:
if `κ : O_X ≅ O` is an isomorphism through which a representative of `φ` is defined on `O_X`,
`η ∈ O` and the point of `O_X` corresponding to `η` is not in the support of `D`, then `η` is not
in the support of `φ_* D`. -/
private theorem notMem_supp_transformDivisor_aux {X Y : Scheme.{0}} [IsReduced X]
    [Y.IsSeparated] {φ : X.RationalMap Y}
    (hφ : ∀ Q : Mori.PrimeDivisor Y,
      {P : Mori.PrimeDivisor X | RationalMap.transformPrimeDivisor φ P = some Q}.Subsingleton)
    {O : Y.Opens} {OX : X.Opens} (κ : OX.toScheme ≅ O.toScheme)
    (hκ : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : OX ≤ g.domain, X.homOfLE hO ≫ g.hom = κ.hom ≫ O.ι)
    {η : Y} (hηO : η ∈ O) (D : RDivisor X)
    (hx : OX.ι (κ.inv ⟨η, hηO⟩) ∉ (D.supp : Set X)) :
    η ∉ ((RationalMap.transformDivisor φ D).supp : Set Y) := by
  classical
  obtain ⟨g, hg, hOg, hgκ⟩ := hκ
  intro hη
  obtain ⟨Q, hQ, hηQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hη
  have hQg : Q.genericPoint ⤳ η := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact hηQ
  have hQO : Q.genericPoint ∈ O := hQg.mem_open O.isOpen hηO
  let q : O.toScheme := ⟨Q.genericPoint, hQO⟩
  let p : OX.toScheme := κ.inv q
  have hκp : κ.hom p = q := by
    show (κ.inv ≫ κ.hom) q = q
    rw [κ.inv_hom_id]; rfl
  have hco : Order.coheight (OX.ι p) = 1 := by
    rw [Topology.IsOpenEmbedding.coheight_eq _ OX.ι.isOpenEmbedding,
      ← Topology.IsOpenEmbedding.coheight_eq _ κ.hom.isOpenEmbedding, hκp,
      ← Topology.IsOpenEmbedding.coheight_eq _ O.ι.isOpenEmbedding]
    exact Q.coheight_genericPoint
  let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco
  have hPg : P.genericPoint = OX.ι p :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco
  have hPdom : P.genericPoint ∈ g.domain := hOg (by rw [hPg]; exact p.2)
  have hE : Q.genericPoint = g.hom ⟨P.genericPoint, hPdom⟩ := by
    have h1 : (X.homOfLE hOg) p = ⟨P.genericPoint, hPdom⟩ :=
      Subtype.ext ((Scheme.homOfLE_apply _ _).trans hPg.symm)
    rw [← h1, ← Scheme.Hom.comp_apply, hgκ, Scheme.Hom.comp_apply, hκp]
    rfl
  have hT : RationalMap.transformPrimeDivisor φ P = some Q :=
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPdom hE
  have hcoef : (RationalMap.transformDivisor φ D).coeff Q = D.coeff P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT (fun E' hE' => hφ Q hE' hT) D
  have hDP : D.coeff P ≠ 0 := by rw [← hcoef]; exact hQ
  have hxP : OX.ι (κ.inv ⟨η, hηO⟩) ∈ P.support := by
    have hs : q ⤳ (⟨η, hηO⟩ : O.toScheme) :=
      O.ι.isOpenEmbedding.isInducing.specializes_iff.mp
        (show O.ι q ⤳ O.ι ⟨η, hηO⟩ from hQg)
    have h2 : P.genericPoint ⤳ OX.ι (κ.inv ⟨η, hηO⟩) := by
      rw [hPg]
      exact (hs.map κ.inv.continuous).map OX.ι.continuous
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.mp h2
  exact hx (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hDP, hxP⟩)

end Aux

variable {X U Z Y : Scheme.{0}}
  {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
  {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- **The augmented base locus across a step of the minimal model program.** Let `φ : X ⤏ Y` be
a step of the `(K + Δ)`-minimal model program over `U`, so that `Y` lies over `U` through
`fY ≫ πZ`, and let `A` be an `ℝ`-divisor on `X`, big over `U`, such that `𝐁₊(A/U)` contains no
non-klt centre of `(X, Δ)`. Then no non-klt centre `W` of `(Y, φ_* Δ)` is contained in
`𝐁₊(φ_* A/U)`. -/
@[mmp "lem_bcv_scaling_one_step_augmented"]
public theorem IsMMPStep.not_subset_augmentedBaseLocusOver {π : X ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)}
    {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z} {φ : X.RationalMap Y}
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) {A : RDivisor X}
    (hA : RDivisor.IsBigOver π A)
    (hAcentre : ∀ T : Set X, IsNonKltCentre sX Δ T →
      ¬ T ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    {W : Set Y} (hW : IsNonKltCentre sY (RationalMap.transformDivisor φ Δ) W) :
    ¬ W ⊆ (RDivisor.augmentedBaseLocusOver (fY ≫ πZ) (RationalMap.transformDivisor φ A) :
      Set Y) := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := h.isGrothendieckProjective.isProper
  have hfs : f ≫ sZ = sX := hc.isContraction.comp_eq
  have hfYs : fY ≫ sZ = sY := h.comp_eq
  have hbc := h.isBirationalContractionOver
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, hfYs]
  have hmod : MMP.Flips.IsModificationOf f fY φ := by
    rcases h.divisorial_or_flip with ⟨-, -, hmod⟩ | hfl
    · exact hmod
    · exact hfl.isFlip.isModificationOf
  have hlc := h.isLogCanonical
  have hK : K.IsCanonicalDivisor sX n := hlc.2.1
  have hlpX : IsLogPair sX Δ :=
    ⟨hlc.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2
      fun P => (hlc.1.isBoundary P).1, n, K, hK, hlc.2.2.1⟩
  have hover : φ.compHom sY = sX.toRationalMap := by
    calc φ.compHom sY = φ.compHom ((fY ≫ πZ) ≫ sU) := by rw [hπYs]
      _ = (φ.compHom (fY ≫ πZ)).compHom sU :=
        (Helpers_lem_bsl_nef_not_contracted.compHom_comp_eq φ (fY ≫ πZ) sU).symm
      _ = π.toRationalMap.compHom sU := by rw [hbc.isOver]
      _ = (π ≫ sU).toRationalMap := by
        rw [← Scheme.RationalMap.compHom_toRationalMap]
        rfl
      _ = sX.toRationalMap := by rw [hπs]
  obtain ⟨θ, hθb, hθ, -⟩ :=
    MMP.Flips.IsModificationOf.exists_ringHom_functionField hXn hYn hZv hfs hfYs hmod
  have hlin : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sY
      ∀ c : ℂ, θ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c :=
    MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq hover θ hθ
  have hdimX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdimY : topologicalKrullDim Y = n := by
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sY
    let e : Y.functionField ≃ₐ[ℂ] X.functionField :=
      { RingEquiv.ofBijective θ hθb with commutes' := hlin }
    rw [MMP.Mori.topologicalKrullDim_eq_trdeg_functionField sY, ← hdimX,
      MMP.Mori.topologicalKrullDim_eq_trdeg_functionField sX, e.trdeg_eq]
  have hex := fun Q => h.existsUnique_transformPrimeDivisor_eq_some Q
  have hcoef : ∀ (P : Mori.PrimeDivisor X) (Q : Mori.PrimeDivisor Y),
      RationalMap.transformPrimeDivisor φ P = some Q → ∀ D : RDivisor X,
      (RationalMap.transformDivisor φ D).coeff Q = D.coeff P := fun P Q hPQ D =>
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hPQ
      (fun E' hE' => (hex Q).unique hE' hPQ) D
  haveI : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sY]; infer_instance⟩
  obtain ⟨-, F, n', K', b, hFW, hlb, hb0⟩ := hW
  have hn' : n' = n := by
    obtain ⟨a₀, ⟨hK', -⟩, -⟩ := hlb
    have := hK'.topologicalKrullDim_eq
    rw [hdimY] at this
    exact_mod_cast this.symm
  rw [hn'] at hlb
  have hFc : (F.center : Set Y) = closure {F.f F.E.genericPoint} := by
    rw [MMP.Flips.ProperDivisorOver.center_eq_toDivisorOver_center]
    exact F.toDivisorOver.center_eq_closure_genericPoint
  set η : Y := F.f F.E.genericPoint with hηdef
  have hηF : IsGenericPoint η (F.center : Set Y) := by rw [hFc]; exact isGenericPoint_closure
  have hηW : η ∈ W := by
    rw [← hFW, hFc]; exact subset_closure rfl
  obtain ⟨ψ, hψ⟩ := hmod.1.exists_isInverse
  have hiso := h.isIsoNear_of_isLogDiscrepancy_nonpos hψ hlb hb0 F rfl hηF
  obtain ⟨O, OX, hηO', ι, g, hg, hOg, hgι⟩ := hiso
  have hηO : η ∈ O := hηO' rfl
  have hOd : Dense (O : Set Y) := O.isOpen.dense ⟨η, hηO⟩
  have hOXd : Dense (OX : Set X) :=
    OX.isOpen.dense ⟨OX.ι (ι.hom ⟨η, hηO⟩), (ι.hom ⟨η, hηO⟩).2⟩
  let e'' : Y.PartialIso X := ⟨O, hOd, OX, hOXd, ι⟩
  have he'' : e''.toRationalMap = ψ := by
    rw [← hg, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨O, hOd, le_rfl, hOg, ?_⟩
    have h0 : Y.homOfLE (le_refl O) = 𝟙 _ := by
      rw [← cancel_mono O.ι]
      simp
    change Y.homOfLE (le_refl O) ≫ ι.hom ≫ OX.ι = Y.homOfLE hOg ≫ g.hom
    rw [hgι, h0, Category.id_comp]
  have hφ'' : e''.symm.toRationalMap = φ := by
    obtain ⟨e, he1, he2⟩ := hψ
    have := MMP.Positivity.PartialIso.symm_toRationalMap_eq (he''.trans he2.symm)
    exact this.trans he1
  have hκ : ∃ g' : X.PartialMap Y, g'.toRationalMap = φ ∧
      ∃ hO : OX ≤ g'.domain, X.homOfLE hO ≫ g'.hom = ι.symm.hom ≫ O.ι := by
    refine ⟨e''.symm.toPartialMap, hφ'', le_rfl, ?_⟩
    change X.homOfLE (le_refl OX) ≫ (ι.symm.hom ≫ O.ι) = ι.symm.hom ≫ O.ι
    have : X.homOfLE (le_refl OX) = 𝟙 _ := by
      rw [← cancel_mono OX.ι]
      simp
    rw [this, Category.id_comp]
  let e : Y.functionField ≃+* X.functionField := RingEquiv.ofBijective θ hθb
  let θ' : X.functionField →+* Y.functionField := (e.symm : X.functionField →+* Y.functionField)
  have hθ' : Spec.map (CommRingCat.ofHom θ') ≫ X.fromSpecStalk (genericPoint X) =
      ψ.fromFunctionField := by
    have h1 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
      hψ θ hθ
    have h2 : Spec.map (CommRingCat.ofHom θ') ≫ Spec.map (CommRingCat.ofHom θ) = 𝟙 _ := by
      rw [← Spec.map_comp]
      have : CommRingCat.ofHom θ ≫ CommRingCat.ofHom θ' = 𝟙 _ := by
        ext x
        exact e.symm_apply_apply x
      rw [this, Spec.map_id]
    rw [← h1, ← Category.assoc, h2, Category.id_comp]
  have he : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sY
      ∀ c : ℂ, e (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c :=
    fun c => hlin c
  let ν' : Valuation X.functionField ℤᵐ⁰ := F.valuation.comap θ'
  have hνν : ν'.comap θ = F.valuation := by
    refine Valuation.ext fun x => ?_
    simp only [ν', Valuation.comap_apply]
    exact congrArg F.valuation (e.symm_apply_apply x)
  have hdiv : MMP.Flips.IsDivisorOfFunctionField ℂ sX ν' :=
    F.isDivisorOfFunctionField.comap_ringEquiv e he
  have hcen : MMP.Flips.HasNonemptyCenter ℂ sX ν' :=
    MMP.Flips.IsDivisorOfFunctionField.hasNonemptyCenter
      (haveI := h.isProjectiveVariety_source; inferInstance) hdiv
  obtain ⟨-, Dd, hDd⟩ := id hcen
  obtain ⟨-, hK0, hKD, -⟩ := (MMP.Flips.isLogCanonical_iff_logDiscrepancy sX n K Δ).1
    h.isLogCanonical
  obtain ⟨a, ha⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hXn hK0
      hKD Dd
  have ha' : MMP.Flips.IsLogDiscrepancy sX n K Δ ν' a := by rw [← hDd]; exact ha
  have hb' : MMP.Flips.IsLogDiscrepancy sY n K' (RationalMap.transformDivisor φ Δ) (ν'.comap θ) b := by
    rw [hνν]; exact hlb
  have hab : a ≤ b := h.le_of_isLogDiscrepancy θ hθ ha' hb'
  have hnk : IsNonKltCentre sX Δ (Dd.center : Set X) :=
    ⟨hlpX, Dd, n, K, a, rfl, ha, hab.trans hb0⟩
  have hgen : IsGenericPoint (OX.ι (ι.hom ⟨η, hηO⟩)) (Dd.center : Set X) :=
    MMP.Flips.ProperDivisorOver.isGenericPoint_center_of_restrict_eq_iso (φ := ψ) θ' hθ' ι
      ⟨g, hg, hOg, hgι⟩ F Dd hDd hηF hηO
  obtain ⟨H, hH, D0, hD00, hD0T, hlinD⟩ :=
    h.exists_isRelativelyAmple_rLinearlyEquivalentOver_add_transformDivisor hA
      (ι := Unit) (T := fun _ => (Dd.center : Set X)) (fun _ => hAcentre _ hnk)
  have hxD0 : OX.ι (ι.hom ⟨η, hηO⟩) ∉ (D0.supp : Set X) := by
    intro hx
    exact hD0T () (by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) D0.supp.isClosed)
  have hxD0' : OX.ι (ι.symm.inv ⟨η, hηO⟩) ∉ (D0.supp : Set X) := hxD0
  have hηnot : η ∉ ((RationalMap.transformDivisor φ D0).supp : Set Y) :=
    notMem_supp_transformDivisor_aux (fun Q P hP P' hP' => (hex Q).unique hP hP') ι.symm hκ hηO
      D0 hxD0'
  have hD0nn : 0 ≤ RationalMap.transformDivisor φ D0 := by
    intro Q
    obtain ⟨P, hP, -⟩ := hex Q
    have := hcoef P Q hP D0
    change 0 ≤ (RationalMap.transformDivisor φ D0).coeff Q
    rw [this]
    exact hD00 P
  have hmem : RationalMap.transformDivisor φ D0 ∈
      RDivisor.realLinearSystemOver (fY ≫ πZ) (RationalMap.transformDivisor φ A - H) :=
    ⟨hD0nn, rLinearlyEquivalentOver_of_sub_eq_aux hlinD (by abel)⟩
  intro hWsub
  have h1 : RDivisor.augmentedBaseLocusOver (fY ≫ πZ) (RationalMap.transformDivisor φ A) ≤
      RDivisor.stableBaseLocusOver (fY ≫ πZ) (RationalMap.transformDivisor φ A - H) :=
    iInf₂_le H hH
  have h2 : RDivisor.stableBaseLocusOver (fY ≫ πZ) (RationalMap.transformDivisor φ A - H) ≤
      (RationalMap.transformDivisor φ D0).supp :=
    iInf₂_le (RationalMap.transformDivisor φ D0) hmem
  exact hηnot (h2 (h1 (hWsub hηW)))

end MMP.BCHM
