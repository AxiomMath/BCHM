module
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepQFactorial
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDiscrepancyMonotone
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepIsoNearNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreTransport
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionTrdeg

/-!
# A step of the minimal model program preserves dlt pairs

Let `φ : X ⤏ Y` be a step of the `(K_X + Δ)`-minimal model program over `U` (`BCHM.IsMMPStep`), a
divisorial contraction or a flip of a `(K_X + Δ)`-negative extremal ray. If `(X, Δ)` is
divisorially log terminal (`BCHM.IsDivisoriallyLogTerminal`), then so is `(Y, φ_* Δ)`, where
`φ_* Δ = Mori.RationalMap.transformDivisor φ Δ`.

Indeed, `(X, Δ - ⌊Δ⌋)` is klt, so `Y` is `ℚ`-factorial and `K_Y + φ_* Δ` is `ℝ`-Cartier; the
coefficients of `φ_* Δ` are coefficients of `Δ`, and log discrepancies do not decrease along the
step, so `(Y, φ_* Δ)` is log canonical. Every non-klt centre of `(Y, φ_* Δ)` has its generic point
in an open set on which `φ⁻¹` is an isomorphism, and its image there is a non-klt centre of
`(X, Δ)`, near whose generic point `(X, Δ)` is log smooth; transporting along the isomorphism shows
that `(Y, φ_* Δ)` is log smooth near the generic point of every non-klt centre, hence dlt.

## Main results

* `BCHM.IsMMPStep.isDivisoriallyLogTerminal_transformDivisor`: if `(X, Δ)` is dlt and
  `φ : X ⤏ Y` is a step of the `(K_X + Δ)`-minimal model program over `U`, then `(Y, φ_* Δ)` is
  dlt.

## Implementation notes

The push-forward `φ_* Δ` is the birational transform `Mori.RationalMap.transformDivisor`.
The variety `Y` carries the instances `IsIntegral Y` and `LocallyOfFiniteType sY` needed to state
divisorial log terminality on it; they follow from the normality of `Y` recorded in the step.

The base field is `ℂ`, as in [BCHM].

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori

/-! ### Transport of log smoothness along an open immersion -/

section LogSmoothTransport

/-- A point of a scheme locally of finite type over a field which is closed after an open
immersion into it is closed. -/
private theorem isClosed_singleton_image_of_isOpenImmersion {V X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (j : V ⟶ X) [IsOpenImmersion j] {x : V}
    (hx : IsClosed ({x} : Set V)) : IsClosed ({j x} : Set X) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({j x} : Set X) = j '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image j.isOpenEmbedding.toIsInducing
    j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- Being a simple normal crossing divisor passes to the restriction along an open immersion into
an open subscheme on which the divisor is snc. -/
private theorem isSNCDivisor_comap_of_forall_mem {V X : Scheme.{0}}
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian X] [IsNormal X]
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX]
    (j : V ⟶ X) [IsOpenImmersion j] (U : X.Opens) (hjU : ∀ v, j v ∈ U)
    {S : Divisor X} (hS : MMP.Intersection.IsReducedEffective S)
    (hU : MMP.Flips.IsSNCDivisor (U.ι ≫ sX) (S.restrictOpen U)) :
    MMP.Flips.IsSNCDivisor (j ≫ sX)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) S
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn) := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  refine ⟨fun E => hS (OpenWeilRestriction.primeDivisorMap j E), fun E' hE' => ?_, fun p hp => ?_⟩
  · set P := OpenWeilRestriction.primeDivisorMap j E' with hP
    have hSP : S P ≠ 0 := by
      have := (Finsupp.mem_support_iff (f := Finsupp.comapDomain
        (OpenWeilRestriction.primeDivisorMap j) S
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn)).mp hE'
      exact this
    have hlfp : LocallyOfFinitePresentation (P.idealSheaf.subschemeι ≫ sX) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := P.idealSheaf.subschemeι ≫ sX)).mpr inferInstance
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff j sX P.idealSheaf
      E'.idealSheaf
      (MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E')).mpr ?_
    intro z hz
    have hxU : P.idealSheaf.subschemeι z ∈ U := by
      obtain ⟨v, hv⟩ := hz
      rw [← hv]; exact hjU v
    have hxP : P.idealSheaf.subschemeι z ∈ P.support := by
      have : P.idealSheaf.subschemeι z ∈ Set.range P.idealSheaf.subschemeι := ⟨z, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    obtain ⟨EU, hEU⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι P
        ⟨_, hxU⟩ hxP
    have hEUs : EU ∈ (S.restrictOpen U).support := by
      rw [Finsupp.mem_support_iff]
      change S (OpenWeilRestriction.primeDivisorMap U.ι EU) ≠ 0
      rw [hEU]; exact hSP
    have hsm := hU.2.1 EU hEUs
    exact ((MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff U.ι sX P.idealSheaf
      EU.idealSheaf (by
        rw [← hEU]
        exact MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap U.ι EU)).mp hsm)
      z ⟨⟨_, hxU⟩, rfl⟩
  · have hxc : IsClosed ({j p} : Set X) := isClosed_singleton_image_of_isOpenImmersion sX j hp
    let q : U := ⟨j p, hjU p⟩
    have hq : IsClosed ({q} : Set U) := by
      have : ({q} : Set U) = U.ι ⁻¹' {j p} := by
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => h ▸ rfl, fun h => U.ι.isOpenEmbedding.injective h⟩
      rw [this]
      exact hxc.preimage U.ι.continuous
    have h1 := (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff U.ι S q).mp
      (hU.2.2 q hq)
    have e : U.ι q = j p := rfl
    rw [e] at h1
    exact (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j S p).mpr h1

/-- Smoothness passes to an open immersion into the smooth locus. -/
private theorem isSmoothScheme_of_isOpenImmersion {V X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (j : V ⟶ X) [IsOpenImmersion j]
    (hj : ∀ v, j v ∈ Mori.smoothLocus sX) : IsSmoothScheme (j ≫ sX) := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus]
  exact eq_top_iff.2 fun v _ => hj v

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => MMP.Flips.coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      MMP.Flips.coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- An open subscheme on which the structure morphism is smooth lies in the smooth locus. -/
private theorem le_smoothLocus_of_isSmoothScheme {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (U : X.Opens)
    (h : IsSmoothScheme (U.ι ≫ sX)) : U ≤ Mori.smoothLocus sX := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme at h
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus] at h
  intro x hx
  have : (⟨x, hx⟩ : U) ∈ U.ι ⁻¹ᵁ Mori.smoothLocus sX := h ▸ trivial
  exact this

/-- **Transport of log smoothness along a local isomorphism.** Let `φ : X ⤏ Y` be a rational
map, `κ : O_X ≅ O` an isomorphism of open subschemes through which a representative of `φ` is
defined on `O_X`, and `(U, Δ|_U)` log smooth. Then `(U', φ_* Δ|_{U'})` is log smooth for the open
`U' ⊆ O` corresponding to `U ∩ O_X`. -/
private theorem exists_isLogSmooth_restrictOpen_of_iso {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated] {φ : X.RationalMap Y} {Δ : RDivisor X}
    (hcoef : ∀ (P : Mori.PrimeDivisor X) (Q : Mori.PrimeDivisor Y),
      RationalMap.transformPrimeDivisor φ P = some Q →
      (RationalMap.transformDivisor φ Δ).coeff Q = Δ.coeff P)
    (hpair : IsLogPair sY (RationalMap.transformDivisor φ Δ))
    {O : Y.Opens} {OX : X.Opens} (κ : OX.toScheme ≅ O.toScheme)
    (hκ : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : OX ≤ g.domain, X.homOfLE hO ≫ g.hom = κ.hom ≫ O.ι)
    (hcomm : κ.hom ≫ O.ι ≫ sY = OX.ι ≫ sX)
    {U : X.Opens} (hU : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ))
    {η : Y} (hηO : η ∈ O) (hηU : OX.ι (κ.inv ⟨η, hηO⟩) ∈ U) :
    ∃ U' : Y.Opens, η ∈ U' ∧
      IsLogSmooth (U'.ι ≫ sY)
        (DivisorWithCoeffs.restrictOpen U' (RationalMap.transformDivisor φ Δ)) := by
  classical
  obtain ⟨g, hg, hOg, hgκ⟩ := hκ
  set Γ := RationalMap.transformDivisor φ Δ with hΓ
  let j' : O.toScheme ⟶ X := κ.inv ≫ OX.ι
  let V' : O.toScheme.Opens := j' ⁻¹ᵁ U
  let U' : Y.Opens := O.ι ''ᵁ V'
  have hηU' : η ∈ U' := ⟨⟨η, hηO⟩, hηU, rfl⟩
  haveI : Nonempty U' := ⟨⟨η, hηU'⟩⟩
  have hrange : Set.range U'.ι ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, -, hw⟩ := x.2
    exact ⟨w, hw⟩
  let l : U'.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι U'.ι hrange
  have hl : l ≫ O.ι = U'.ι := IsOpenImmersion.lift_fac _ _ hrange
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l O.ι
  let j'' : U'.toScheme ⟶ X := l ≫ j'
  have hjU : ∀ v, j'' v ∈ U := by
    intro v
    have hv : U'.ι v ∈ O.ι ''ᵁ V' := v.2
    obtain ⟨w, hw, hwv⟩ := hv
    have : l v = w := O.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hl]; exact hwv.symm)
    change j' (l v) ∈ U
    rw [this]; exact hw
  have hjsY : j'' ≫ sX = U'.ι ≫ sY := by
    show (l ≫ κ.inv ≫ OX.ι) ≫ sX = _
    rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc κ.inv, κ.inv_hom_id,
      Category.id_comp, ← Category.assoc, hl]
  have hcoef' : ∀ Q'' : Mori.PrimeDivisor U'.toScheme,
      (DivisorWithCoeffs.restrictOpen U' Γ).coeff Q'' =
        Δ.coeff (OpenWeilRestriction.primeDivisorMap j'' Q'') := by
    intro Q''
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    set P := OpenWeilRestriction.primeDivisorMap j'' Q'' with hPdef
    set Q := OpenWeilRestriction.primeDivisorMap U'.ι Q'' with hQdef
    have hPg : P.genericPoint = j'' Q''.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    have hQg : Q.genericPoint = U'.ι Q''.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    set z : O.toScheme := l Q''.genericPoint with hz
    have hPz : P.genericPoint = OX.ι (κ.inv z) := by rw [hPg]; rfl
    have hPdom : P.genericPoint ∈ g.domain := hOg (by rw [hPz]; exact (κ.inv z).2)
    have hE : Q.genericPoint = g.hom ⟨P.genericPoint, hPdom⟩ := by
      have h1 : (X.homOfLE hOg) (κ.inv z) = ⟨P.genericPoint, hPdom⟩ :=
        Subtype.ext ((Scheme.homOfLE_apply _ _).trans hPz.symm)
      have h2 : g.hom ⟨P.genericPoint, hPdom⟩ = O.ι z := by
        rw [← h1, ← Scheme.Hom.comp_apply, hgκ, Scheme.Hom.comp_apply]
        congr 1
        rw [← Scheme.Hom.comp_apply, κ.inv_hom_id]; rfl
      rw [h2, hQg, hz, ← Scheme.Hom.comp_apply, hl]
    exact hcoef P Q (MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPdom hE)
  have hsmooth : IsSmoothScheme (U'.ι ≫ sY) := by
    rw [← hjsY]
    exact isSmoothScheme_of_isOpenImmersion sX j''
      (fun v => le_smoothLocus_of_isSmoothScheme sX U hU.isSmoothScheme (hjU v))
  have hSred : MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor Δ) := by
    intro P
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    by_cases h : P ∈ Δ.support <;> simp [h]
  have hUsnc : MMP.Flips.IsSNCDivisor (U.ι ≫ sX)
      ((MMP.Intersection.reducedDivisor Δ).restrictOpen U) := by
    have := hU.isSNCDivisor
    rwa [MMP.Intersection.reducedDivisor_restrictOpen] at this
  have hsnc0 := isSNCDivisor_comap_of_forall_mem sX j'' U hjU hSred hUsnc
  have hdiv : MMP.Intersection.reducedDivisor (DivisorWithCoeffs.restrictOpen U' Γ) =
      Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j'')
        (MMP.Intersection.reducedDivisor Δ)
        (OpenWeilRestriction.primeDivisorMap_injective j'').injOn := by
    refine Finsupp.ext fun Q'' => ?_
    rw [Finsupp.comapDomain_apply]
    show (MMP.Intersection.reducedDivisor (DivisorWithCoeffs.restrictOpen U' Γ)).coeff Q'' =
      (MMP.Intersection.reducedDivisor Δ).coeff (OpenWeilRestriction.primeDivisorMap j'' Q'')
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf, MMP.Intersection.coeff_reducedDivisorOf]
    simp only [Finsupp.mem_support_iff]
    have h2 : (DivisorWithCoeffs.restrictOpen U' Γ) Q'' =
        Δ (OpenWeilRestriction.primeDivisorMap j'' Q'') := hcoef' Q''
    rw [h2]
  refine ⟨U', hηU', isLogPair_restrictOpen' hpair U', hsmooth, ?_⟩
  rw [hdiv]
  rwa [hjsY] at hsnc0

end LogSmoothTransport

variable {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
  {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- If `φ : X ⤏ Y` is a step of the `(K_X + Δ)`-minimal model program over `U` and `(X, Δ)` is
divisorially log terminal, then `(Y, RationalMap.transformDivisor φ Δ)` is divisorially log
terminal. -/
@[mmp "lem_bcv_scaling_one_step_dlt"]
public theorem IsMMPStep.isDivisoriallyLogTerminal_transformDivisor {π : X ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)}
    {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z} {φ : X.RationalMap Y}
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) (hΔ : IsDivisoriallyLogTerminal sX Δ) :
    IsDivisoriallyLogTerminal sY (MMP.Mori.RationalMap.transformDivisor φ Δ) := by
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
  have hK : K.IsCanonicalDivisor sX n := h.isLogCanonical.2.1
  have hklt := hΔ.isKawamataLogTerminal_sub_smul_roundDown h.isQFactorial hK zero_lt_one le_rfl
  have hQY : MMP.Fourfold.IsQFactorial sY := h.isQFactorial_target hklt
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
  have hbd : MMP.Flips.IsBoundary (RationalMap.transformDivisor φ Δ) := fun Q => by
    obtain ⟨P, hP, -⟩ := hex Q
    rw [hcoef P Q hP]
    exact hΔ.isBoundary P
  obtain ⟨KY, hKY⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hYn hdimY
  have hpair : IsLogPair sY (RationalMap.transformDivisor φ Δ) :=
    ⟨hYn, fun P => (hbd P).1, n, KY, hKY, hQY.isCartierCombination _⟩
  haveI : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sY]; infer_instance⟩
  refine (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hpair hbd).mpr ?_
  intro W hW η hη
  obtain ⟨-, E, n', K', b, hEW, hlb, hb0⟩ := hW
  have hn' : n' = n := by
    obtain ⟨a₀, ⟨hK', -⟩, -⟩ := hlb
    have := hK'.topologicalKrullDim_eq
    rw [hdimY] at this
    exact_mod_cast this.symm
  subst hn'
  have hηE : IsGenericPoint η (E.center : Set Y) := by rw [hEW]; exact hη
  obtain ⟨ψ, hψ⟩ := hmod.1.exists_isInverse
  have hiso := h.isIsoNear_of_isLogDiscrepancy_nonpos hψ hlb hb0 E rfl hηE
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
  have hcomm : ι.symm.hom ≫ O.ι ≫ sY = OX.ι ≫ sX := by
    have hgover : e''.symm.toPartialMap.hom ≫ sY = e''.symm.toPartialMap.domain.ι ≫ sX := by
      letI : X.Over (Spec (.of ℂ)) := ⟨sX⟩
      letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      haveI : IsSeparated (Y ↘ Spec (.of ℂ)) := (inferInstance : IsSeparated sY)
      have h1 : e''.symm.toPartialMap.toRationalMap.IsOver (Spec (.of ℂ)) := by
        change e''.symm.toRationalMap.IsOver (Spec (.of ℂ))
        rw [hφ'']
        exact Scheme.RationalMap.isOver_iff.mpr hover
      exact Scheme.PartialMap.isOver_iff.mp
        (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h1)
    have : (ι.symm.hom ≫ O.ι) ≫ sY = OX.ι ≫ sX := hgover
    rwa [Category.assoc] at this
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
  let ν' : Valuation X.functionField ℤᵐ⁰ := E.valuation.comap θ'
  have hνν : ν'.comap θ = E.valuation := by
    refine Valuation.ext fun x => ?_
    simp only [ν', Valuation.comap_apply]
    exact congrArg E.valuation (e.symm_apply_apply x)
  have hdiv : MMP.Flips.IsDivisorOfFunctionField ℂ sX ν' :=
    E.isDivisorOfFunctionField.comap_ringEquiv e he
  have hcen : MMP.Flips.HasNonemptyCenter ℂ sX ν' :=
    MMP.Flips.IsDivisorOfFunctionField.hasNonemptyCenter
      (haveI := h.isProjectiveVariety_source; inferInstance) hdiv
  obtain ⟨-, D, hD⟩ := id hcen
  obtain ⟨-, hK0, hKD, -⟩ := (MMP.Flips.isLogCanonical_iff_logDiscrepancy sX n' K Δ).1
    h.isLogCanonical
  obtain ⟨a, ha⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hXn hK0
      hKD D
  have ha' : MMP.Flips.IsLogDiscrepancy sX n' K Δ ν' a := by rw [← hD]; exact ha
  have hb' : MMP.Flips.IsLogDiscrepancy sY n' K' (RationalMap.transformDivisor φ Δ)
      (ν'.comap θ) b := by
    rw [hνν]; exact hlb
  have hab : a ≤ b := h.le_of_isLogDiscrepancy θ hθ ha' hb'
  have hnk : IsNonKltCentre sX Δ (D.center : Set X) :=
    ⟨hΔ.toIsLogPair, D, n', K, a, rfl, ha, hab.trans hb0⟩
  have hgen : IsGenericPoint (OX.ι (ι.hom ⟨η, hηO⟩)) (D.center : Set X) :=
    MMP.Flips.ProperDivisorOver.isGenericPoint_center_of_restrict_eq_iso (φ := ψ) θ' hθ' ι
      ⟨g, hg, hOg, hgι⟩ E D hD hηE hηO
  obtain ⟨U, hxU, hUls⟩ :=
    (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hΔ.toIsLogPair hΔ.isBoundary).mp hΔ
      _ hnk _ hgen
  exact exists_isLogSmooth_restrictOpen_of_iso (fun P Q hPQ => hcoef P Q hPQ Δ) hpair ι.symm hκ
    hcomm hUls hηO hxU

end MMP.BCHM
