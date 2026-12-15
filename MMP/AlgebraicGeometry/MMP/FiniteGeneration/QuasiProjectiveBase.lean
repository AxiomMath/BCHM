module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToFAllDimensions
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExists
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.ProjectiveBase
public import MMP.AlgebraicGeometry.Positivity.BigRestrictOpenBase
public import MMP.AlgebraicGeometry.Positivity.PseffRestrictOpenBase
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.SectionAlgebraRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveFiniteType
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionBig
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.FiniteBaseModification
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FiniteBaseChange
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.PullbackNormal
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction

/-!
# Finite generation over a normal quasi-projective base

Let `U` be a normal quasi-projective complex variety, `π : X ⟶ U` a projective morphism and
`(X, Δ)` a klt pair with `K_X + Δ` `ℚ`-Cartier, such that either `Δ` is big over `U` and
`K_X + Δ` is pseudo-effective over `U`, or `K_X + Δ` is big over `U`. Then the section algebra
`R(π, K_X + Δ)` is finitely generated over `U`.

Indeed, a klt compactification `π̄ : X̄ ⟶ Ū` of `π` over a normal projective compactification `Ū`
of `U` has `X = π̄⁻¹(U)` and `(K_X̄ + Δ̄)|_X = K_X + Δ`, with `(X̄, Δ̄)` klt. Since `K_X` is
integral, `Δ` and its closure `Δ̄` are `ℚ`-divisors, so `K_X̄ + Δ̄` is `ℚ`-Cartier, and the
bigness and pseudo-effectivity hypotheses pass to `π̄`. Finite generation over the projective base
`Ū` then restricts to finite generation over the open subset `U`.

## Main results

* `sectionAlgebraFiniteType_of_isBigOver_of_isQuasiProjectiveVariety`: under either bigness
  hypothesis, if `K_X + Δ` is `ℚ`-Cartier then `R(π, K_X + Δ)` is finitely generated over `U`.

## Implementation notes

The varieties are over `ℂ` in `Scheme.{0}`, with the scheme-theoretic properties of `X` as
instances, `π` a morphism over `ℂ`, `π ≫ s_U = s_X`, and an explicit canonical divisor `K` of `X`
of dimension `n`, the klt condition `Flips.IsKawamataLogTerminal sX n K Δ` containing that
`(X, Δ)` is a log pair. The base `U` is a normal quasi-projective variety,
`Mori.IsQuasiProjectiveVariety ℂ sU` with `IsNormal U`.

The projectivity of `π` is not a separate hypothesis: both bigness over `U`
(`Mori.RDivisor.IsBigOver`) and pseudo-effectivity over `U` (`Mori.RDivisor.IsPseudoEffectiveOver`)
contain `IsGrothendieckProjective π`.

"`K_X + Δ` is `ℚ`-Cartier" means that the `ℝ`-divisor `K + Δ` is the image of a `ℚ`-Cartier
`ℚ`-divisor `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (3)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- An isomorphism is projective. -/
private theorem isProjective_of_isIso_aux {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

private theorem toRationalMap_ofIso_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

private theorem symm_ofIso_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]

private theorem isInverse_of_isIso_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    MMP.Mori.RationalMap.IsInverse f.toRationalMap (inv f).toRationalMap := by
  refine ⟨Scheme.PartialIso.ofIso (asIso f), toRationalMap_ofIso_aux f, ?_⟩
  rw [symm_ofIso_aux]
  exact toRationalMap_ofIso_aux (inv f)

private theorem isSeparated_terminal_of_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id_aux {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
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
private theorem isRCartierPullback_id_aux {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    isPullback_id_aux (L j) _⟩, hD⟩

/-- **An isomorphism is `D`-non-positive for an `ℝ`-Cartier divisor `D`.** Let `e : X ⟶ Z` be an
isomorphism of normal varieties over `ℂ` and projective morphisms `π : X ⟶ U`, `π_Z : Z ⟶ U` with
`e ≫ π_Z = π`. If `D` is an `ℝ`-Cartier divisor on `X`, then `e_* D` is the `ℝ`-Cartier divisor
pulling back to `D`, and `e` is `D`-non-positive. -/
private theorem isRCartierPullback_and_isNonPositive_of_isIso {X Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (e : X ⟶ Z) [IsIso e] (hes : e ≫ sZ = sX) (hX : IsNormalVariety ℂ sX)
    (hZ : IsNormalVariety ℂ sZ) {π : X ⟶ U} {πZ : Z ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπZ : IsGrothendieckProjective πZ) (heπ : e ≫ πZ = π) {D : RDivisor X}
    (hc : IsCartierCombination D) :
    IsRCartierPullback e (Mori.RationalMap.transformDivisor e.toRationalMap D) D ∧
      BCHM.RationalMap.IsNonPositive sX sZ π πZ e.toRationalMap D := by
  classical
  have hYq : IsNormalVariety ℂ (e ≫ sZ) := hes ▸ hX
  haveI : IsDominant e := inferInstance
  haveI : IsDominant (inv e) := inferInstance
  haveI := isSeparated_terminal_of_aux hZ
  have hqb : IsBirationalMorphism e := isBirationalMorphism_of_isIso e
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv e) hc
  have hGc : IsCartierCombination G :=
    Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback hG
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback e hGc
  have h1 := IsRCartierPullback.comp hG hG'
  rw [IsIso.hom_inv_id] at h1
  obtain ⟨m, r, L, hL, hKΔ⟩ := hc
  have hKΔ' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hKΔ
  have h2 := isRCartierPullback_id_aux hL hKΔ'
  have hGD := IsRCartierPullback.eq (𝟙 X) h1 h2
  rw [hGD] at hG'
  have hpb : IsRCartierPullback e G D := hG'
  have hpush : Mori.RationalMap.transformDivisor e.toRationalMap D = G :=
    transformDivisor_of_isRCartierPullback hZ hYq hqb hpb
  rw [hpush]
  refine ⟨hpb, ?_⟩
  haveI : IsProper e := inferInstance
  haveI : IsProper πZ := hπZ.isProper
  have hover : MMP.Flips.RationalMap.IsOver π πZ e.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, ← heπ, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hcodim := RationalMap.isMorphismInCodimOne_of_isOver hX π πZ e.toRationalMap hover
  have hnotinv : ∀ F, ¬ RationalMap.IsInverseExceptional e.toRationalMap F := by
    intro F hF
    obtain ⟨E, hE, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hZ hYq hqb F
    exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e E F).2 hE)
  have hcr : IsCommonResolution sX sZ e.toRationalMap (𝟙 X) e :=
    { isNormalVariety := by rw [Category.id_comp]; exact hX
      isGrothendieckProjective_fst := AlgebraicGeometry.isProjective_id X
      isBirationalMorphism_fst := isBirationalMorphism_of_isIso _
      isGrothendieckProjective_snd := isProjective_of_isIso_aux e
      isBirationalMorphism_snd := hqb
      comp_eq_comp := by rw [Category.id_comp]; exact hes
      exists_isInverse_compHom := by
        refine ⟨Scheme.Hom.toRationalMap (𝟙 X), ?_, ?_⟩
        · simpa using isInverse_of_isIso_aux (𝟙 X)
        · rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
            ← Scheme.RationalMap.compHom_toRationalMap]
          simp }
  refine ⟨⟨hπ, hπZ, hqb, hover, hcodim, hnotinv⟩, X, 𝟙 X, e, hcr, inferInstance, inferInstance,
    D, D, h2, ?_, by simp, ?_⟩
  · rw [hpush]; exact hpb
  · intro P hP
    simp at hP

/-- The inclusion of a nonempty open subscheme of an integral scheme is birational. -/
private theorem isBirationalMorphism_ι_aux {Y : Scheme.{0}} [IsIntegral Y] (W : Y.Opens)
    [Nonempty W] : IsBirationalMorphism W.ι := by
  haveI : IsDominant W.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty W
  have hU : Dense ((⊤ : W.toScheme.Opens) : Set W.toScheme) := dense_univ
  have hd : Dense ((((⊤ : W.toScheme.Opens)).ι ≫ W.ι).opensRange : Set Y) := by
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    exact W.ι.denseRange.dense_image W.ι.continuous hU
  let e : W.toScheme.PartialIso Y :=
    { source := ⊤
      dense_source := hU
      target := (((⊤ : W.toScheme.Opens)).ι ≫ W.ι).opensRange
      dense_target := hd
      iso := (((⊤ : W.toScheme.Opens)).ι ≫ W.ι).isoOpensRange }
  refine ⟨e, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, hU, le_rfl, le_top, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, e, Scheme.Hom.isoOpensRange_hom_ι]
  exact (Scheme.homOfLE_ι_assoc _ _ _).trans
    (by rw [Scheme.topIso_hom]; exact (Scheme.homOfLE_ι_assoc _ _ _).symm)

/-- The restriction of a `ℤ`-divisor to an open is the divisor restriction. -/
private theorem restrictOpen_eq_restrictDivisor_aux {Y : Scheme.{0}} (W : Y.Opens)
    (D : Divisor Y) :
    DivisorWithCoeffs.restrictOpen W D =
      MMP.FourfoldProofs.FractionalLogComplexProof.restrictDivisor W D := by
  refine Finsupp.ext fun E => ?_
  rw [MMP.FourfoldProofs.FractionalLogComplexProof.restrictDivisor_apply]
  change (DivisorWithCoeffs.restrictOpen W D).coeff E = _
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  have : OpenWeilRestriction.primeDivisorMap W.ι E =
      MMP.FourfoldProofs.FractionalLogComplexProof.primeDivisorOfOpens W E :=
    PrimeDivisor.genericPoint_injective
      ((OpenWeilRestriction.genericPoint_primeDivisorMap W.ι E).trans
        (MMP.FourfoldProofs.FractionalLogComplexProof.genericPoint_primeDivisorOfOpens W E).symm)
  rw [this]
  rfl

/-- **A canonical divisor of an open subscheme extends to a canonical divisor of the ambient
variety.** If `T` is a canonical divisor of a nonempty open `W` of a normal variety `X̄`, then
there is a canonical divisor `K'` of `X̄` with `K'|_W = T`: any canonical divisor of `X̄` differs
on `W` from `T` by a principal divisor, which lifts to `X̄`. -/
private theorem exists_isCanonicalDivisor_restrictOpen_eq {Xbar : Scheme.{0}}
    {sXbar : Xbar ⟶ Spec (.of ℂ)} [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar]
    [CompactSpace Xbar] (hXbar : IsNormalVariety ℂ sXbar) {n : ℕ} {Kbar : Divisor Xbar}
    (hK : Kbar.IsCanonicalDivisor sXbar n) (W : Xbar.Opens) [Nonempty W] [CompactSpace W]
    {T : Divisor W.toScheme} (hT : T.IsCanonicalDivisor (W.ι ≫ sXbar) n) :
    ∃ K' : Divisor Xbar, K'.IsCanonicalDivisor sXbar n ∧
      DivisorWithCoeffs.restrictOpen W K' = T := by
  have hKW := Divisor.IsCanonicalDivisor.restrictOpen hXbar hK W
  have hWv := hXbar.restrictOpen W
  have lin := MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor (W.ι ≫ sXbar) hWv hKW hT
  obtain ⟨χ, hχ⟩ := lin
  haveI : IsIntegral W.toScheme := hWv.1.toIsIntegral
  obtain ⟨ψ, hψ, hψχ⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq
    (isBirationalMorphism_ι_aux W) χ
  have hpr := MMP.FourfoldProofs.FractionalLogComplexProof.principalDivisor_pullbackRationalFunction_ι
    W ψ hψ
  rw [hψχ] at hpr
  refine ⟨Kbar - Mori.principalDivisor ψ, ?_, ?_⟩
  · refine Divisor.IsCanonicalDivisor.of_linearlyEquivalent hK ⟨ψ⁻¹, ?_⟩
    rw [Mori.principalDivisor_inv]
    abel
  · have h1 : DivisorWithCoeffs.restrictOpen W (Kbar - Mori.principalDivisor ψ) =
        DivisorWithCoeffs.restrictOpen W Kbar -
          DivisorWithCoeffs.restrictOpen W (Mori.principalDivisor ψ) :=
      DivisorWithCoeffs.ext' fun P => by
        simp only [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_sub]
    rw [h1, restrictOpen_eq_restrictDivisor_aux W (Mori.principalDivisor ψ), ← hpr, ← hχ]
    abel

/-- A klt pair for one canonical divisor is klt for any other canonical divisor. -/
private theorem isKawamataLogTerminal_of_isCanonicalDivisor_aux {X : Scheme.{0}}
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
  exact ⟨h.1, hK', hc, fun F hF b hb => h.2.2.2 F hF b
    (Helpers_lem_bcv_non_klt_centres_strata.isLogDiscrepancy_of_canonical_aux hK h.2.2.1 hb)⟩

private theorem mapPrimeDivisors_apply_eq_zero_aux {X Y : Scheme.{0}} {R : Type*}
    [AddCommMonoid R]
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
private theorem coeff_closure_of_genericPoint_eq_aux {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P' : Mori.PrimeDivisor X} {P : Mori.PrimeDivisor Y}
    (h : j P'.genericPoint = P.genericPoint) : (DivisorWithCoeffs.closure j D) P = D P' := by
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P' P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E' P).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (j.isOpenEmbedding.injective (h'.trans h.symm))

/-- The restriction to `j₀(X)` of the closure of a divisor is its push-forward along the
isomorphism `X ⟶ j₀(X)`. -/
private theorem restrictOpen_closure_eq_transformDivisor_aux {X X0 : Scheme.{0}} [IsReduced X]
    [IsSeparated (X0 ↘ ⊤_ Scheme)] (j0 : X ⟶ X0)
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
  rw [coeff_closure_of_genericPoint_eq_aux e D heQ]
  exact coeff_closure_of_genericPoint_eq_aux j0 D (P' := Q)
    (P := OpenWeilRestriction.primeDivisorMap U0.ι P')
    (Eq.trans (by rw [← he, Scheme.Hom.comp_apply, heQ]) hPη.symm)

/-- The birational transform commutes with a change of coefficients. -/
private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

open RingedSpaceModuleAdjunction in
/-- **The pull-back of a relatively ample Cartier divisor along an isomorphism is relatively
ample.** -/
private theorem isRelativelyAmpleCartier_of_isPullback_of_isIso_aux {X Z U : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (e : X ⟶ Z) [IsIso e] {πZ : Z ⟶ U} {L : Divisor Z} {L' : Divisor X}
    {hB : ∀ Y : irreducibleComponents X, e (componentGenericPoint X Y) ∉ L.supp}
    (hp : L.IsPullback e hB L') (hL : IsRelativelyAmpleCartier πZ L) :
    IsRelativelyAmpleCartier (e ≫ πZ) L' := by
  obtain ⟨hLc, hamp⟩ := hL
  have hL'c := hp.isCartier hLc
  haveI := hLc.isInvertibleModule_divisorialSheaf
  haveI := hL'c.isInvertibleModule_divisorialSheaf
  refine ⟨hL'c, fun V hV => ?_⟩
  have h := hamp V hV
  change Stacks.Ample.IsAmple (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).toScheme
    ((modulePullback (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).ι.toLRSHom.toShHom).obj L'.divisorialSheaf)
  have h1 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom (e ∣_ (πZ ⁻¹ᵁ V)) _ h
  haveI : Stacks.Ample.IsInvertibleModule (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).toScheme
      (Stacks.AmpleLocallyClosed.pullbackModule (e ∣_ (πZ ⁻¹ᵁ V))
        ((modulePullback (πZ ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj L.divisorialSheaf)) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj _ _
  haveI : Stacks.Ample.IsInvertibleModule (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).toScheme
      ((modulePullback (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).ι.toLRSHom.toShHom).obj L'.divisorialSheaf) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj _ _
  refine (Stacks.RelativeVeryAmple.isAmple_congr _ _ ?_).mp h1
  have e1 : (Scheme.Modules.pullback (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).ι).obj L'.divisorialSheaf ≅
      (Scheme.Modules.pullback (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).ι).obj
        ((Scheme.Modules.pullback e).obj L.divisorialSheaf) :=
    (Scheme.Modules.pullback _).mapIso (Divisor.IsPullback.divisorialSheafIso (hBc := hLc) hp)
  exact (Scheme.Modules.pullbackComp (e ∣_ (πZ ⁻¹ᵁ V)) (πZ ⁻¹ᵁ V).ι).app L.divisorialSheaf ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι e (πZ ⁻¹ᵁ V))).app L.divisorialSheaf ≪≫
    ((Scheme.Modules.pullbackComp (e ⁻¹ᵁ (πZ ⁻¹ᵁ V)).ι e).app L.divisorialSheaf).symm ≪≫
    e1.symm

/-- **Pseudo-effectivity is transported by an isomorphism over the base.** -/
private theorem isPseudoEffectiveOver_transformDivisor_of_isIso_aux {X Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [U.IsSeparated]
    (e : X ⟶ Z) [IsIso e] (hes : e ≫ sZ = sX) (hX : IsNormalVariety ℂ sX)
    (hZ : IsNormalVariety ℂ sZ) {π : X ⟶ U} {πZ : Z ⟶ U} (hπZ : IsGrothendieckProjective πZ)
    (heπ : e ≫ πZ = π) (hbc : BCHM.RationalMap.IsBirationalContractionOver π πZ e.toRationalMap)
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver π) :
    RDivisor.IsPseudoEffectiveOver πZ (Mori.RationalMap.transformDivisor e.toRationalMap D) := by
  classical
  subst heπ
  have hYq : IsNormalVariety ℂ (e ≫ sZ) := hes ▸ hX
  have hqb : IsBirationalMorphism e := isBirationalMorphism_of_isIso e
  haveI : IsDominant e := inferInstance
  refine ⟨hπZ, fun A' hA' ε hε => ?_⟩
  obtain ⟨m, r, L, hm, hr, hL, hA'eq⟩ := hA'
  have hLc : ∀ j, (L j).IsCartier := fun j => (hL j).1
  have hB : ∀ j (Y : irreducibleComponents X), e (componentGenericPoint X Y) ∉ (L j).supp :=
    fun j Y => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant e (L j) Y
  choose L' hL'p using fun j => (hLc j).exists_isPullback (hB j)
  have hApb : IsRCartierPullback e A' (∑ j, r j • Divisor.toRDivisor (L' j)) :=
    ⟨m, r, L, L', hLc, hA'eq, fun j => ⟨hB j, hL'p j⟩, rfl⟩
  have hAamp : IsRelativelyAmple (e ≫ πZ) (∑ j, r j • Divisor.toRDivisor (L' j)) :=
    ⟨m, r, L', hm, hr, fun j => isRelativelyAmpleCartier_of_isPullback_of_isIso_aux e (hL'p j)
      (hL j), rfl⟩
  have hbig := hD.2 _ hAamp ε hε
  have h1 := hbc.isBigOver_transformDivisor hX hZ hbig
  have h2 : Mori.RationalMap.transformDivisor e.toRationalMap
      (∑ j, r j • Divisor.toRDivisor (L' j)) = A' :=
    transformDivisor_of_isRCartierPullback hZ hYq hqb hApb
  have h3 : Mori.RationalMap.transformDivisor e.toRationalMap
      (D + ε • ∑ j, r j • Divisor.toRDivisor (L' j)) =
      Mori.RationalMap.transformDivisor e.toRationalMap D + ε • A' := by
    rw [← h2]
    simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_smul]
  rwa [h3] at h1

end Aux

/-- **Finite generation over a normal quasi-projective base** (BCHM Theorem 1.2 (3)). Let `U` be
a normal quasi-projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical
divisor of `X` of dimension `n` and `(X, Δ)` a klt pair such that either `Δ` is big over `U` and
`K + Δ` is pseudo-effective over `U`, or `K + Δ` is big over `U` (each of which contains the
projectivity of `π`). If `K + Δ` is `ℚ`-Cartier, that is, the image of a `ℚ`-Cartier
`ℚ`-divisor `D`, then the section algebra `R(π, K + Δ)` is finitely generated over `U`. -/
@[mmp "lem_bmn_qp_fg"]
public theorem sectionAlgebraFiniteType_of_isBigOver_of_isQuasiProjectiveVariety {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U]
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    {D : QDivisor X} (hD : D.toRDivisor = Divisor.toRDivisor K + Δ) (hDQ : D.IsQCartier)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    (Divisor.toRDivisor K + Δ).SectionAlgebraFiniteType π := by
  classical
  have hπp : IsGrothendieckProjective π := hbig.elim (·.1.1) (·.1)
  obtain ⟨Ubar, sUbar, ι, hι, hUbN, hUbP, hιs, Xbar, hXI, hXLN, hXN, hXC, sXbar, hXLF, πbar, j,
    hj, hXbN, hXbP, hπbar, hπbars, hjπ, hjr, Kbar, hkltbar⟩ :=
    (MMP.BCHM.theoremsAToF n).existenceOfLogTerminalModels.exists_kltCompactification sU hU sX π
      hπp hπ K Δ hklt
  haveI := hι
  haveI := hj
  haveI := hXI
  haveI := hXLN
  haveI := hXN
  haveI := hXC
  haveI := hXLF
  set V : Ubar.Opens := ι.opensRange with hVdef
  set X' : Xbar.Opens := πbar ⁻¹ᵁ V with hX'def
  have hrj : Set.range j = Set.range X'.ι := by
    rw [Scheme.Opens.range_ι, ← hjr]
    rfl
  have hrι : Set.range ι = Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rfl
  let e : X ≅ X'.toScheme := IsOpenImmersion.isoOfRangeEq j X'.ι hrj
  let g : U ≅ V.toScheme := IsOpenImmersion.isoOfRangeEq ι V.ι hrι
  have he : e.hom ≫ X'.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j _ hrj
  have hg : g.hom ≫ V.ι = ι := IsOpenImmersion.isoOfRangeEq_hom_fac ι _ hrι
  have hcomm : e.hom ≫ (πbar ∣_ V) = π ≫ g.hom := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, he,
      hjπ, Category.assoc, hg]
  haveI hXne : Nonempty X := ⟨genericPoint X⟩
  haveI hX'ne : Nonempty X' := ⟨e.hom (Classical.arbitrary X)⟩
  haveI : IsIntegral X'.toScheme := isIntegral_of_isOpenImmersion X'.ι
  haveI : CompactSpace X'.toScheme := QuasiCompact.compactSpace_of_compactSpace e.inv
  have hX'v : IsNormalVariety ℂ (X'.ι ≫ sXbar) := hXbN.restrictOpen X'
  haveI : LocallyOfFiniteType (X'.ι ≫ sXbar) := inferInstance
  have hes : e.hom ≫ (X'.ι ≫ sXbar) = sX := by
    rw [← Category.assoc, he, ← hπbars, ← Category.assoc, hjπ, Category.assoc, hιs, hπ]
  have hXv : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  obtain ⟨πU, hπU⟩ : ∃ πU : X'.toScheme ⟶ U, πU = e.inv ≫ π := ⟨_, rfl⟩
  have heπ : e.hom ≫ πU = π := by simp [hπU]
  have hπUp : IsGrothendieckProjective πU := by
    rw [hπU]; exact IsProjective.comp_iso e.symm hπp
  have hπU' : πU ≫ g.hom = πbar ∣_ V := by
    rw [hπU, Category.assoc, ← hcomm]
    simp
  obtain ⟨hpb, hnp⟩ := isRCartierPullback_and_isNonPositive_of_isIso e.hom hes hXv hX'v hπp hπUp
    heπ hklt.2.2.1
  have hkltX' := hnp.isKawamataLogTerminal_transformDivisor hklt hX'v
  obtain ⟨K', hK'can, hK'res⟩ :=
    exists_isCanonicalDivisor_restrictOpen_eq hXbN hkltbar.2.1 X' hkltX'.2.1
  have hkltK' := isKawamataLogTerminal_of_isCanonicalDivisor_aux hXbN hkltbar.2.1 hK'can hkltbar
  -- the boundary and its restriction
  haveI : IsSeparated (Xbar ↘ ⊤_ Scheme) := isSeparated_terminal_of_aux hXbN
  haveI : IsSeparated (X'.toScheme ↘ ⊤_ Scheme) := isSeparated_terminal_of_aux hX'v
  haveI : IsReduced X := inferInstance
  have hΔres : DivisorWithCoeffs.restrictOpen X' (DivisorWithCoeffs.closure j Δ) =
      Mori.RationalMap.transformDivisor e.hom.toRationalMap Δ :=
    restrictOpen_closure_eq_transformDivisor_aux j X' e.hom he Δ
  have hres : DivisorWithCoeffs.restrictOpen X'
      (Divisor.toRDivisor K' + DivisorWithCoeffs.closure j Δ) =
      Mori.RationalMap.transformDivisor e.hom.toRationalMap (Divisor.toRDivisor K + Δ) := by
    have h1 : DivisorWithCoeffs.restrictOpen X'
        (Divisor.toRDivisor K' + DivisorWithCoeffs.closure j Δ) =
        DivisorWithCoeffs.restrictOpen X' (Divisor.toRDivisor K') +
          DivisorWithCoeffs.restrictOpen X' (DivisorWithCoeffs.closure j Δ) :=
      DivisorWithCoeffs.ext' fun P => by
        simp only [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add]
    have h2 : DivisorWithCoeffs.restrictOpen X' (Divisor.toRDivisor K') =
        Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X' K') :=
      DivisorWithCoeffs.ext' fun P => by
        simp only [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
    have h3 : Mori.RationalMap.transformDivisor e.hom.toRationalMap (Divisor.toRDivisor K) =
        Divisor.toRDivisor (Mori.RationalMap.transformDivisor e.hom.toRationalMap K) :=
      transformDivisor_mapCoeffs_aux (Int.castAddHom ℝ) _ K
    rw [h1, h2, hK'res, hΔres, map_add, h3]
  -- the `ℚ`-divisor `D̄`
  obtain ⟨ΔQ, hΔQ⟩ : ∃ ΔQ : QDivisor X, ΔQ = D - Divisor.toQDivisor K := ⟨_, rfl⟩
  have hΔR : QDivisor.toRDivisor ΔQ = Δ := by
    rw [hΔQ, map_sub, QDivisor.toRDivisor_toQDivisor, hD]
    abel
  have hDbarR : QDivisor.toRDivisor (Divisor.toQDivisor K' + DivisorWithCoeffs.closure j ΔQ) =
      Divisor.toRDivisor K' + DivisorWithCoeffs.closure j Δ := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor]
    congr 1
    rw [← hΔR]
    exact (transformDivisor_mapCoeffs_aux (Rat.castHom ℝ).toAddMonoidHom j.toRationalMap ΔQ).symm
  have hDbarQ : (Divisor.toQDivisor K' + DivisorWithCoeffs.closure j ΔQ).IsQCartier :=
    QDivisor.isQCartier_of_isCartierCombination (by rw [hDbarR]; exact hkltK'.2.2.1)
  -- transfer of bigness and pseudo-effectivity
  haveI hUint : IsIntegral U := hU.toIsVariety.toIsIntegral
  haveI hUsep : U.IsSeparated := ⟨isSeparated_terminal_of_aux ⟨hU.toIsVariety, inferInstance⟩⟩
  haveI hUbint : IsIntegral Ubar := hUbN.1.toIsIntegral
  haveI : LocallyOfFiniteType sUbar := hUbN.1.toLocallyOfFiniteType
  haveI : IsNormal Ubar := hUbN.2
  haveI hVne : Nonempty V.toScheme := ⟨g.hom (genericPoint U)⟩
  haveI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have hproj' : IsGrothendieckProjective (πU ≫ g.hom) := by
    rw [hπU']; exact IsProjective.of_isPullback (isPullback_morphismRestrict πbar V) hπbar
  have hbc := hnp.isBirationalContractionOver
  have hbigtr : ∀ (B : RDivisor X) (Bbar : RDivisor Xbar), B.IsBigOver π →
      DivisorWithCoeffs.restrictOpen X' Bbar =
        Mori.RationalMap.transformDivisor e.hom.toRationalMap B → Bbar.IsBigOver πbar := by
    intro B Bbar hB hBres
    have h1 := hbc.isBigOver_transformDivisor hXv hX'v hB
    have h2 : RDivisor.IsBigOver (πU ≫ g.hom) _ :=
      (RDivisor.isBigOver_comp_iff (isBirationalMorphism_of_isIso g.hom) hproj' _).2 h1
    rw [hπU', ← hBres] at h2
    exact (RDivisor.isBigOver_restrictOpen_iff (sU := sUbar) hπbar V Bbar).1 h2
  have hpsetr : ∀ (B : RDivisor X) (Bbar : RDivisor Xbar), B.IsPseudoEffectiveOver π →
      DivisorWithCoeffs.restrictOpen X' Bbar =
        Mori.RationalMap.transformDivisor e.hom.toRationalMap B →
        Bbar.IsPseudoEffectiveOver πbar := by
    intro B Bbar hB hBres
    have h1 := isPseudoEffectiveOver_transformDivisor_of_isIso_aux e.hom hes hXv hX'v hπUp heπ
      hbc hB
    have h2 : RDivisor.IsPseudoEffectiveOver (πU ≫ g.hom)
        (Mori.RationalMap.transformDivisor e.hom.toRationalMap B) :=
      RDivisor.IsPseudoEffectiveOver.of_comp_isFinite (π := πU) (π' := πU ≫ g.hom)
        (ν := g.inv) (isBirationalMorphism_of_isIso g.inv) hproj' (by simp) h1
    rw [hπU', ← hBres] at h2
    exact RDivisor.IsPseudoEffectiveOver.of_restrictOpen (k := ℂ) hUbN.1 hπbar V h2
  have hbigbar : RDivisor.IsBigOver πbar (DivisorWithCoeffs.closure j Δ) ∧
        RDivisor.IsPseudoEffectiveOver πbar
          (Divisor.toRDivisor K' + DivisorWithCoeffs.closure j Δ) ∨
      RDivisor.IsBigOver πbar (Divisor.toRDivisor K' + DivisorWithCoeffs.closure j Δ) := by
    rcases hbig with ⟨hΔb, hpse⟩ | hb
    · exact Or.inl ⟨hbigtr Δ _ hΔb hΔres, hpsetr _ _ hpse hres⟩
    · exact Or.inr (hbigtr _ _ hb hres)
  -- finite generation over `Ū`, then over `U`
  have hfgbar := sectionAlgebraFiniteType_of_isBigOver hUbP hπbars hkltK' hDbarR hDbarQ hbigbar
  have h1 := DivisorWithCoeffs.SectionAlgebraFiniteType.restrictOpen hfgbar V
  rw [hres] at h1
  have h2 : (Mori.RationalMap.transformDivisor e.hom.toRationalMap
      (Divisor.toRDivisor K + Δ)).SectionAlgebraFiniteType πU := by
    have := DivisorWithCoeffs.SectionAlgebraFiniteType.comp h1 g.inv
    rwa [← hπU', Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  exact (hnp.sectionAlgebraFiniteType_iff hXv hX'v).2 h2

end MMP.BCHM
