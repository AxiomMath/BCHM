module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.SpecialFamily
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.PltDatum
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.TerminalDatum
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.BadSequenceContradiction
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.BadSequencePltDatum
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.BadSequenceTerminalDatum
public import MMP.AlgebraicGeometry.Singularities.Dlt.BoundaryLowering
public import MMP.AlgebraicGeometry.Singularities.DltFloor.PrimeFloorPlt
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
import all MMP.AlgebraicGeometry.MMP.SpecialFiniteness.BadSequenceTerminalDatum
import all MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SameExceptionalSmall

/-!
# Special finiteness for one component and one exceptional set

Suppose that finiteness of models (`BCHM.FinitenessOfModels`) holds in dimension `n - 1`, with
`n ≥ 1`. Let `U` be a normal projective variety, `π : X ⟶ U` a surjective projective morphism from
a `ℚ`-factorial normal variety `X` of dimension `n`, `V` a rational affine subspace of the
`ℝ`-divisors on `X`, `S` a finite set of prime divisors of `X` and `T ∈ S`, `(X, Δ₀)` a dlt pair
with `∑_{P ∈ S} P ≤ Δ₀`, `𝔉` a finite set of prime divisors with `T ∉ 𝔉`, and `A₁ ≥ 0` a `π`-ample
`ℚ`-Cartier `ℚ`-divisor. Write `𝔐(V, S, A₁, 𝔉)` for the family of birational contractions
`φ : X ⤏ Y` over `U` singled out by `BCHM.RationalMap.IsInSpecialFamily`. Then there are finitely
many `φ_1, …, φ_k` in `𝔐(V, S, A₁, 𝔉)` such that for every `φ` in the family there is an index `j`
for which `φ ∘ φ_j⁻¹` is an isomorphism near the transform `φ_{j*} T`.

## Main results

* `BCHM.FinitenessOfModels.exists_isIsoNear_of_isInSpecialFamily`: the finite list of models
  in `𝔐(V, S, A₁, 𝔉)` controlling every member near the transform of `T`.

## Implementation notes

The setting is that of `BCHM.FinitenessOfModels`: varieties over `ℂ` in `Scheme.{0}`, the
scheme-theoretic properties of `X` quantified as instances, the dimension of `X` its topological
Krull dimension, and `π` a morphism of varieties, `π ≫ s_U = s_X`.

The divisor `S` is `∑_{P ∈ S} P` for a finite set `S` of prime divisors, as in
`BCHM.RationalMap.IsInSpecialFamily`. The finite list `φ_1, …, φ_k` is indexed by `Fin k`, with
targets `Y j` and structure morphisms `π_{Y j} : Y j ⟶ U`.

The composite `φ ∘ φ_j⁻¹ : Y_j ⤏ Y` is a rational map `χ` with `χ ∘ φ_j = φ`, written with
`AlgebraicGeometry.Scheme.RationalMap.comp` in diagrammatic order (`φ_j.comp χ = φ`); since `φ_j`
is birational this determines `χ`. Forming the composite needs `Y_j` nonempty and `φ_j` dominant;
both hold for a birational contraction and are recorded with the list. The transform `φ_{j*} T` is
a prime divisor `T_j` because `T ∉ 𝔉`, expressed as
`Mori.RationalMap.transformPrimeDivisor φ_j T = some T_j`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsPltDatum

open MMP.Mori

/-- A plt datum admits a terminal datum (`IsTerminalDatum`) on a log resolution, together with a
restriction of its boundary to the reduced subscheme of the strict transform `T'` which is a
terminal pair. -/
private theorem exists_isTerminalDatum_canonical {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X U : Scheme.{0}} {Y : ℕ → Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sY : ∀ i, Y i ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] [∀ i, IsLocallyNoetherian (Y i)]
    [∀ i, IsNormal (Y i)] (hU : Mori.IsProjectiveVariety k sU) (hUn : IsNormalVariety k sU)
    (hX : Fourfold.IsQFactorial sX) {π : X ⟶ U} (hπs : π ≫ sU = sX) {πY : ∀ i, Y i ⟶ U}
    {n : ℕ} {K : Divisor X} {φ : ∀ i, X.RationalMap (Y i)} {T : Mori.PrimeDivisor X}
    {A : QDivisor X} {S : Finset (Mori.PrimeDivisor X)} {Δ : QDivisor X} {β : ℝ} {I : Set ℕ}
    {Θ : ℕ → RDivisor X} (h : IsPltDatum sX sY π πY n K φ T A S Δ β I Θ)
    {𝔉 : Set (Mori.PrimeDivisor X)}
    (h𝔉 : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformDivisor (φ i) (Finsupp.single P (1 : ℝ)) = 0 ↔ P ∈ 𝔉) :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
      (_ : CompactSpace X') (f : X' ⟶ X) (_ : LocallyOfFiniteType (f ≫ sX))
      (T' : Mori.PrimeDivisor X') (a : ℚ) (H : Divisor X') (Δ' : RDivisor X') (β' : ℝ)
      (Θ' : ℕ → RDivisor X'),
      IsTerminalDatum sX (f ≫ sX) sY π πY φ T I f T' a H Δ' β' Θ' ∧
      ∃ (_ : IsIntegral T'.idealSheaf.subscheme) (_ : IsLocallyNoetherian T'.idealSheaf.subscheme)
        (_ : IsNormal T'.idealSheaf.subscheme) (_ : CompactSpace T'.idealSheaf.subscheme)
        (_ : LocallyOfFiniteType (T'.idealSheaf.subschemeι ≫ f ≫ sX))
        (Ψ : RDivisor T'.idealSheaf.subscheme),
        (Δ' - Finsupp.single T' 1).IsRestriction T'.idealSheaf.subschemeι T' Ψ ∧
          IsTerminalPair (T'.idealSheaf.subschemeι ≫ f ≫ sX) Ψ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h.infinite.nonempty
  have hφ₀ := h.isLogCanonicalModel i₀ hi₀
  have hlc₀ := hφ₀.isLogCanonical
  have hXnv : IsNormalVariety k sX := hlc₀.1.isNormalVariety
  have hπp : IsGrothendieckProjective π := hφ₀.isBirationalContractionOver.isGrothendieckProjective
  have hKc : K.IsCanonicalDivisor sX n := hlc₀.2.1
  have hXproj : Mori.IsProjectiveVariety k sX := IsProjectiveVariety.of_isProjective hU hπp hπs
  have hKΔq : (Divisor.toQDivisor K + Δ).IsQCartier :=
    Fourfold.isQCartier_of_isQFactorial sX hX _
  have hroundQ : Δ.roundDown = Finsupp.single T 1 := by
    ext P
    have h1 := congrArg (fun D : Divisor X => D.coeff P) h.roundDown_eq
    simp only [DivisorWithCoeffs.coeff_roundDown, QDivisor.coeff_toRDivisor, Rat.floor_cast] at h1
    simpa only [DivisorWithCoeffs.coeff_roundDown] using h1
  have hplt : IsPltPair sX n K Δ := h.isPurelyLogTerminal.isPltPair hKc hKΔq hroundQ
  obtain ⟨B, hBΔ, hB0, hBT, hB1⟩ := exists_boundary_split h.isPurelyLogTerminal hroundQ
  have hplt' : IsPltPair sX n K (Finsupp.single T 1 + B) := hBΔ ▸ hplt
  obtain ⟨Y, f, hlog, hY, hf, Γ₀, E, T', hΓ₀, hE0, hΓE, hEx, hcrep, hTS, hΓT, hΓlt, hTsm, hΨ0,
    hΨsnc, hTln, hTn, hTterm⟩ :=
    Fourfold.exists_isLogResolution_isRealTerminalPair_restrictPrimeDivisor sX hX n K T B hB0
      hBT hB1 hplt'
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : QuasiCompact (f ≫ sX) := hY.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : IsProper f := hlog.isProper
  haveI : IsDominant f := hf.isDominant
  have hAmpleX : HasAmpleInvertibleSheaf X :=
    (hasAmpleInvertibleSheaf_iff X).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sX
        ((isQuasiProjectiveVariety_iff k sX).1 hXproj.isQuasiProjectiveVariety).2)
  have hfP : IsGrothendieckProjective f :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf f hAmpleX).2
      hlog.isProjectiveMorphism
  have hexcIff := isExceptionalPrimeDivisor_iff_isExceptional hXnv hY hf
  obtain ⟨F, e, he, hF0, hFex, D, hDc, hDQ, hDamp⟩ :=
    exists_isRelativelyAmple_neg_smul_of_isExceptional sX (f ≫ sX) hX hY f rfl
      hlog.isProjectiveMorphism hf
  have hDamp' : Flips.IsRelativelyAmpleCartier f (-D) := by
    haveI := hDc.neg.isInvertibleModule_divisorialSheaf
    exact ⟨hDc.neg, fun U hU =>
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple f _
        inferInstance hDamp).2 U hU⟩
  set FR : RDivisor Y := QDivisor.toRDivisor F with hFR
  have hFR0 : 0 ≤ FR := by
    intro P
    have h0 : (0 : ℚ) ≤ F.coeff P := hF0 P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor F).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hDF : ∀ P, ((D.coeff P : ℤ) : ℝ) = (e : ℝ) * FR.coeff P := by
    intro P
    have h1 := congrArg (fun G : QDivisor Y => G.coeff P) hDQ
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, nsmul_eq_mul] at h1
    rw [hFR, QDivisor.coeff_toRDivisor]
    exact_mod_cast h1
  have hanti : Flips.IsRelativelyAntiAmple f FR := by
    refine ⟨1, fun _ => (e : ℝ)⁻¹, fun _ => -D, le_rfl, fun _ => by positivity,
      fun _ => hDamp', ?_⟩
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    ext P
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_neg,
      Int.cast_neg, smul_eq_mul]
    rw [hDF P]
    change -(FR P) = _
    field_simp
    rfl
  have hFsupp : ∀ G, G ∈ FR.support ↔ Flips.IsExceptionalPrimeDivisor sX f G := by
    intro G
    constructor
    · intro hG
      refine (hexcIff G).2 (hFex G ?_)
      intro h0
      apply Finsupp.mem_support_iff.mp hG
      rw [hFR]
      change ((F G : ℚ) : ℝ) = 0
      rw [h0]; simp
    · intro hG
      exact Finsupp.mem_support_iff.mpr
        (Flips.IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor hXnv.1 hFR0 hanti hG)
  haveI : PerfectField k := PerfectField.ofCharZero
  have hn : topologicalKrullDim X = n := hKc.topologicalKrullDim_eq
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXnv hKc
  have hωK : divisorOfForm ω = K := Finsupp.ext fun Γ => (coeff_divisorOfForm ω Γ).trans (hω Γ)
  obtain ⟨σ, hσ0, hσω⟩ := exists_toPluriForms_eq_aux hω0
  have hσK : formDivisor sX σ = K := by rw [← hωK, ← hσω]; rfl
  have hdimY : topologicalKrullDim Y = n := by
    haveI := hXnv.1
    haveI := hY.1
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf, hn]
  have hτ0 : pullbackRationalPluriForms sX f ω ≠ 0 :=
    MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
      hf.functionFieldMap_bijective
      (MMP.Mori.toNat_trdeg_functionField_of_topologicalKrullDim_eq hn) hω0
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hdimY
  set KY : Divisor Y := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKYdef
  have hKY : KY.IsCanonicalDivisor (f ≫ sX) n := by
    have h := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hτ0
    rw [one_zsmul] at h
    exact hK₀.of_linearlyEquivalent h
  have hKQ : (Divisor.toQDivisor K + (Finsupp.single T 1 + B)).IsQCartier := hBΔ ▸ hKΔq
  have hP' : Mori.IsPair sX (Finsupp.single T 1 + B) := hplt'.1.isPair
  have hpbΓ := isRCartierPullback_of_isCrepantBoundary hP' hKc hKQ hY hf hKY hω0 hωK rfl hcrep
  set Ω₀ : RDivisor Y := QDivisor.toRDivisor (Γ₀ - E) with hΩ₀def
  have hΩ₀ : Flips.IsCrepantBoundaryWith sX f σ (QDivisor.toRDivisor Δ) Ω₀ := by
    refine ⟨hn, hσ0, ?_⟩
    rw [hσK, hσω]
    rw [hBΔ] at hpbΓ
    exact hpbΓ
  have hΓE0 : ∀ P, Γ₀.coeff P = 0 ∨ E.coeff P = 0 := by
    intro P
    have h := congrArg (fun G : QDivisor Y => G.coeff P) hΓE
    change min (Γ₀.coeff P) (E.coeff P) = 0 at h
    rcases min_choice (Γ₀.coeff P) (E.coeff P) with hm | hm
    · exact Or.inl (hm ▸ h)
    · exact Or.inr (hm ▸ h)
  have hΩ₀c : ∀ P, Ω₀ P = ((Γ₀.coeff P : ℚ) : ℝ) - (E.coeff P : ℚ) := by
    intro P
    have := QDivisor.coeff_toRDivisor (Γ₀ - E) P
    rw [hΩ₀def]
    change (QDivisor.toRDivisor (Γ₀ - E)).coeff P = _
    rw [this]
    push_cast [DivisorWithCoeffs.coeff_sub]
    rfl
  have hΓpos : QDivisor.toRDivisor Γ₀ = posPart Ω₀ := by
    ext P
    rw [QDivisor.coeff_toRDivisor Γ₀ P]
    show _ = (posPart Ω₀) P
    simp only [posPart_def, Finsupp.sup_apply, hΩ₀c, Finsupp.coe_zero, Pi.zero_apply]
    exact eq_max_sub_aux (hΓ₀ P) (hE0 P) (hΓE0 P)
  have hgenmem : ∀ P : Mori.PrimeDivisor Y, P.genericPoint ∈ (P.support : Set Y) := fun P => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hEexc : ∀ P : Mori.PrimeDivisor Y, E.coeff P ≠ 0 → Flips.IsExceptionalPrimeDivisor sX f P :=
    fun P hP => (hexcIff P).2 (hEx P hP)
  have hconf : ∀ P : Mori.PrimeDivisor Y, (Γ₀.coeff P ≠ 0 ∨ FR.coeff P ≠ 0) →
      P.genericPoint ∈ Mori.exceptionalSet f ⊔
        (QDivisor.toRDivisor (Finsupp.single T 1 + B)).supp.preimage f.continuous := by
    intro P hP
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
    by_cases hex : Flips.IsExceptionalPrimeDivisor sX f P
    · exact Or.inl (MMP.Positivity.support_subset_exceptionalSet P ((hexcIff P).1 hex) (hgenmem P))
    · refine Or.inr ?_
      have hΓP : Γ₀.coeff P ≠ 0 := by
        rcases hP with h | h
        · exact h
        · exact absurd ((hFsupp P).1 (Finsupp.mem_support_iff.mpr h)) hex
      have hEP : E.coeff P = 0 := by
        by_contra h; exact hex (hEexc P h)
      have hΩP : Ω₀ P ≠ 0 := by
        rw [hΩ₀c, hEP]
        simpa using hΓP
      have := map_genericPoint_mem_supp_of_coeff_ne_zero hXnv hY hf hn hΩ₀ hex hΩP
      rw [← hBΔ] at this
      exact this
  have hT'Γ : T' ∈ Γ₀.support := Finsupp.mem_support_iff.mpr (by
    intro h0
    have h1 : Γ₀.coeff T' = 0 := h0
    rw [hΓT] at h1
    exact one_ne_zero h1)
  obtain ⟨S₀, hsub, hS₀snc⟩ := exists_finset_isSNC_of_isLogResolution hlog.toIsLogResolution
    (Γ₀.support ∪ FR.support) ⟨T', Finset.mem_union_left _ hT'Γ⟩ (by
      intro P hP
      rcases Finset.mem_union.mp hP with hP | hP
      · exact hconf P (Or.inl (Finsupp.mem_support_iff.mp hP))
      · exact hconf P (Or.inr (Finsupp.mem_support_iff.mp hP)))
  set 𝒮 : Divisor Y := Intersection.reducedDivisorOf S₀ with h𝒮def
  have hSsnc : Flips.IsSNCDivisor (f ≫ sX) 𝒮 :=
    ⟨Intersection.isReducedEffective_reducedDivisorOf S₀, hS₀snc.1, fun x _ => hS₀snc.2 x⟩
  have h𝒮coeff : ∀ P, 𝒮.coeff P = if P ∈ S₀ then 1 else 0 := Intersection.coeff_reducedDivisorOf S₀
  have h𝒮Γ : ∀ P, Γ₀.coeff P ≠ 0 → 𝒮.coeff P = 1 := fun P hP => by
    rw [h𝒮coeff, if_pos (hsub (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hP)))]
  have h𝒮F : ∀ P, FR.coeff P ≠ 0 → 𝒮.coeff P = 1 := fun P hP => by
    rw [h𝒮coeff, if_pos (hsub (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP)))]
  have hsmY : IsSmoothScheme (f ≫ sX) := hlog.isSmoothScheme
  haveI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  haveI : Smooth (f ≫ sX) := hsmY.smooth
  haveI : IsSmoothVariety k (f ≫ sX) := ⟨⟩
  haveI : IsIntegral T'.idealSheaf.subscheme := T'.integral
  haveI : IsLocallyNoetherian T'.idealSheaf.subscheme := hTln
  haveI : IsNormal T'.idealSheaf.subscheme := hTn
  haveI : Smooth (T'.idealSheaf.subschemeι ≫ f ≫ sX) := hTsm.smooth
  haveI : LocallyOfFiniteType (T'.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : QuasiCompact (T'.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : CompactSpace T'.idealSheaf.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (T'.idealSheaf.subschemeι ≫ f ≫ sX)
  have hΓ₀R0 : 0 ≤ QDivisor.toRDivisor Γ₀ := by
    intro P
    have h0 : (0 : ℚ) ≤ Γ₀.coeff P := hΓ₀ P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor Γ₀).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hΓ₀RS : (QDivisor.toRDivisor Γ₀).support ⊆ 𝒮.support := fun P hP => by
    have h1 := support_toRDivisor_subset Γ₀ hP
    have h2 := h𝒮Γ P (Finsupp.mem_support_iff.mp h1)
    exact Finsupp.mem_support_iff.mpr (by
      show 𝒮.coeff P ≠ 0
      rw [h2]; exact one_ne_zero)
  have hΓ₀RT : (QDivisor.toRDivisor Γ₀).coeff T' = 1 := by
    rw [QDivisor.coeff_toRDivisor, hΓT]; simp
  have hΓ₀R1 : ∀ P, P ≠ T' → (QDivisor.toRDivisor Γ₀).coeff P < 1 := fun P hP => by
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast hΓlt P hP
  have hT'𝒮 : T' ∈ 𝒮.support := hΓ₀RS (by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : (QDivisor.toRDivisor Γ₀).coeff T' = 0 := h0
    rw [hΓ₀RT] at this
    exact one_ne_zero this)
  obtain ⟨Ψ₀, hΨ₀res, hΨ₀term⟩ := exists_isRestriction_isTerminalPair_aux (sY := f ≫ sX) T' Γ₀
    hΓT hTsm hΨsnc hΨ0 hTterm
  obtain ⟨μ, hμ, hμmain⟩ := BCHM.exists_pos_forall_isTerminalPair_isRestriction_add hY.1 hsmY
    hSsnc hT'𝒮 T'.idealSheaf.subschemeι (by exact T'.idealSheaf.range_subschemeι) hΓ₀R0 hΓ₀RS
    hΓ₀RT hΓ₀R1 ⟨Ψ₀, hΨ₀res, hΨ₀term⟩
  obtain ⟨m₁, hm₁, hm₁1, hm₁le⟩ := exists_pos_le_finset (S₀.erase T')
    (fun G => 1 - ((Γ₀.coeff G : ℚ) : ℝ)) (fun G hG => by
      have h1 := hΓlt G (Finset.mem_erase.mp hG).1
      have h2 : ((Γ₀.coeff G : ℚ) : ℝ) < 1 := by exact_mod_cast h1
      linarith)
  set μ₁ : ℝ := min μ m₁ / 2 with hμ₁def
  have hμ₁pos : 0 < μ₁ := by
    have := lt_min hμ hm₁
    rw [hμ₁def]; linarith
  have hμ₁μ : μ₁ < μ := by
    have := min_le_left μ m₁
    rw [hμ₁def]; linarith
  have hμ₁G : ∀ G ∈ S₀, G ≠ T' → μ₁ < 1 - ((Γ₀.coeff G : ℚ) : ℝ) := by
    intro G hG hGT
    have h1 := hm₁le G (Finset.mem_erase.mpr ⟨hGT, hG⟩)
    have h2 := min_le_right μ m₁
    have h3 := lt_min hμ hm₁
    rw [hμ₁def]
    linarith
  haveI : IsNormal U := hUn.2
  have hXcc : ∀ D : RDivisor X, Flips.IsCartierCombination D := fun D =>
    Fourfold.IsQFactorial.isCartierCombination hX D
  obtain ⟨Apb, hApb, -⟩ := Flips.existsUnique_isRCartierPullback f (hXcc A.toRDivisor)
  obtain ⟨t, a, H, ht, ha, haμ, htF, hHeff, hHamp, hHS, hHSsnc, hlinA⟩ :=
    Flips.IsRCartierPullback.exists_qLinearlyEquivalentOver_smul_sub_smul hU hπs hπp rfl hfP hf
      hY.1 hsmY h.isQCartier h.isRelativelyAmple hApb he
      (by rw [hDQ]; exact Nat.cast_smul_eq_nsmul ℚ e F) hDamp' hSsnc
      (c := μ₁ / 2) (by positivity)
  have hμ₁half : μ₁ ≤ 1 / 2 := by
    have := min_le_right μ m₁
    rw [hμ₁def]; linarith
  have hHcoeff0 : ∀ P, 0 ≤ H.coeff P := hHeff
  have hSred : ∀ P, 𝒮.coeff P = 0 ∨ 𝒮.coeff P = 1 := hSsnc.1
  have hHred : ∀ P, H.coeff P = 0 ∨ H.coeff P = 1 := by
    intro P
    have h1 := hHSsnc.1 P
    have h2 := hSred P
    have h3 := hHcoeff0 P
    rw [DivisorWithCoeffs.coeff_add] at h1
    omega
  have hHS' : ∀ P, 𝒮.coeff P = 1 → H.coeff P = 0 := fun P hP => by
    by_contra hne
    have := hHS P hne
    omega
  have hFS : ∀ P, FR.coeff P ≠ 0 → P ∈ S₀ := fun P hP =>
    hsub (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP))
  have hΓS : ∀ P, Γ₀.coeff P ≠ 0 → P ∈ S₀ := fun P hP =>
    hsub (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hP))
  have hFRc : ∀ P, FR.coeff P = ((F.coeff P : ℚ) : ℝ) := fun P => QDivisor.coeff_toRDivisor F P
  have hT'nexc : ¬ Flips.IsExceptionalPrimeDivisor sX f T' := by
    rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hXnv
      hY hf T', hTS, T.coheight_genericPoint]
    decide
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  set Δ' : RDivisor Y := QDivisor.toRDivisor Γ₀ + (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H
    with hΔ'def
  have hΔ'c : ∀ P, Δ'.coeff P =
      ((Γ₀.coeff P : ℚ) : ℝ) + (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro P
    simp only [hΔ'def, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, smul_eq_mul]
  have hΓnn : ∀ P, (0 : ℝ) ≤ ((Γ₀.coeff P : ℚ) : ℝ) := fun P => by exact_mod_cast hΓ₀ P
  have hFnn : ∀ P, 0 ≤ FR.coeff P := fun P => hFR0 P
  have hHnn : ∀ P, (0 : ℝ) ≤ (H.coeff P : ℝ) := fun P => by exact_mod_cast hHcoeff0 P
  have hΔ'0 : ∀ P, 0 ≤ Δ'.coeff P := fun P => by
    rw [hΔ'c]
    have := hΓnn P
    have := hFnn P
    have := hHnn P
    positivity
  have hFT' : FR.coeff T' = 0 := by
    by_contra h0
    exact hT'nexc ((hFsupp T').1 (Finsupp.mem_support_iff.mpr h0))
  have hHT' : H.coeff T' = 0 := hHS' T' (h𝒮Γ T' (by rw [hΓT]; exact one_ne_zero))
  have hΔ'T : Δ'.coeff T' = 1 := by
    rw [hΔ'c, hFT', hHT', hΓT]; simp
  have hΔ'1 : ∀ P, P ≠ T' → Δ'.coeff P < 1 := by
    intro P hPT
    rw [hΔ'c]
    have hFlt : (t : ℝ) * FR.coeff P < μ₁ / 2 := by rw [hFRc]; exact htF P
    by_cases hPS : P ∈ S₀
    · have hS1 : 𝒮.coeff P = 1 := by rw [h𝒮coeff, if_pos hPS]
      have hH0 : H.coeff P = 0 := hHS' P hS1
      have := hμ₁G P hPS hPT
      rw [hH0]
      push_cast
      linarith
    · have hΓ0 : Γ₀.coeff P = 0 := by
        by_contra h0; exact hPS (hΓS P h0)
      have hF0 : FR.coeff P = 0 := by
        by_contra h0; exact hPS (hFS P h0)
      have hH1 : (H.coeff P : ℝ) ≤ 1 := by
        rcases hHred P with h0 | h0 <;> rw [h0] <;> norm_num
      rw [hΓ0, hF0]
      have haμ' : (a : ℝ) < μ₁ / 2 := haμ
      have := mul_le_of_le_one_right haR.le hH1
      simp only [Rat.cast_zero, mul_zero, zero_add]
      linarith
  obtain ⟨m₂, hm₂, -, hm₂le⟩ := exists_pos_le_finset FR.support
    (fun G => (t : ℝ) * FR.coeff G) (fun G hG => by
      have h0 := hFnn G
      have hne : FR.coeff G ≠ 0 := Finsupp.mem_support_iff.mp hG
      exact mul_pos htR (lt_of_le_of_ne h0 (Ne.symm hne)))
  set β' : ℝ := min (min β (a : ℝ)) m₂ with hβ'def
  have hβ'pos : 0 < β' := lt_min (lt_min h.pos haR) hm₂
  have hβ'β : β' ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have hβ'a : β' ≤ (a : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hβ'F : ∀ G, Flips.IsExceptionalPrimeDivisor sX f G → β' ≤ (t : ℝ) * FR.coeff G :=
    fun G hG => (min_le_right _ _).trans (hm₂le G ((hFsupp G).2 hG))
  have hΩex : ∀ i, ∃ Ω : RDivisor Y,
      Flips.IsCrepantBoundaryWith sX f σ (Θ i - A.toRDivisor) Ω := fun i =>
    exists_isCrepantBoundaryWith_aux f hn hσ0 (hXcc _)
  choose Ωi hΩi using hΩex
  have hT' : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) T =
      some T' := Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hXnv f hY.1 hf hTS
  obtain ⟨cΔ, hcΔ⟩ := h.exists_eq_single_add_sum
  have hΔS := support_toRDivisor_sub_single_subset Δ T S cΔ hcΔ
  have hA0R : 0 ≤ A.toRDivisor := by
    intro P
    have h0 : (0 : ℚ) ≤ A.coeff P := h.nonneg P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor A).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hHre : Intersection.IsReducedEffective H := hHred
  have hHexc : ∀ G, H.coeff G ≠ 0 → ¬ Flips.IsExceptionalPrimeDivisor sX f G := by
    intro G hG hex
    have h1 : FR.coeff G ≠ 0 := Finsupp.mem_support_iff.mp ((hFsupp G).2 hex)
    exact hG (hHS' G (h𝒮F G h1))
  have hΔpos : ∀ P, (P = T ∨ P ∈ S) → 0 < (QDivisor.toRDivisor Δ).coeff P := by
    intro P hP
    rw [QDivisor.coeff_toRDivisor]
    rcases hP with rfl | hPS
    · have h1 := congrArg (fun D : QDivisor X => D.coeff P) hBΔ
      simp only [DivisorWithCoeffs.coeff_add] at h1
      rw [← h1, hBT]
      simp [DivisorWithCoeffs.coeff_apply]
    · have h1 := h.le_coeff i₀ hi₀ P hPS
      have h2 := Finsupp.le_def.mp (h.sub_le i₀ hi₀) P
      have h3 := Finsupp.le_def.mp (h.le_sub i₀ hi₀) P
      have hPT : P ≠ T := fun hh => h.not_mem (hh ▸ hPS)
      have h4 : (Finsupp.single T (1 : ℝ) : RDivisor X) P = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply, h4, sub_zero]
        at h1 h2 h3
      have h5 : (0 : ℝ) ≤ A.toRDivisor P := hA0R P
      change (0 : ℝ) < ((Δ.coeff P : ℚ) : ℝ)
      have h6 : (QDivisor.toRDivisor Δ).coeff P = ((Δ.coeff P : ℚ) : ℝ) :=
        QDivisor.coeff_toRDivisor Δ P
      have h7 : ((Δ.coeff P : ℚ) : ℝ) = (QDivisor.toRDivisor Δ) P := h6.symm
      rw [h7]
      linarith [h.pos]
  haveI : Nonempty X := ⟨f (Classical.arbitrary Y)⟩
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hfπ : IsGrothendieckProjective (f ≫ π) := MMP.isProjective_comp hfP hπp
  have hbcf : BCHM.RationalMap.IsBirationalContractionOver (f ≫ π) π f.toRationalMap :=
    BCHM.RationalMap.isBirationalContractionOver_toRationalMap hY.1 hXnv rfl hf hfπ hπp rfl
  have hYi : ∀ i ∈ I, IsNormalVariety k (sY i) := fun i hi =>
    ⟨(h.isLogCanonicalModel i hi).isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hfT' : Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap T' = some T := by
    obtain ⟨G₀, hG₀, -⟩ := BCHM.existsUnique_transformPrimeDivisor_eq_some hXnv hY.1 hf T
    have h1 := Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hXnv
      hY.1 hf hG₀
    rw [hT'] at h1
    rw [Option.some.inj h1]
    exact hG₀
  have hcompbind : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) P =
        (Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap P).bind
          (Mori.RationalMap.transformPrimeDivisor (φ i)) := fun i hi P =>
    transformPrimeDivisor_comp_eq_bind hY (hXnv) (hYi i hi) hbcf
      (h.isLogCanonicalModel i hi).isBirationalContractionOver P
  have hnone : ∀ i ∈ I, ∀ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (φ i) Q = none ↔ Q ∈ 𝔉 := by
    intro i hi Q
    rw [← h𝔉 i hi Q, Mori.RationalMap.transformDivisor_single]
    cases hQ : Mori.RationalMap.transformPrimeDivisor (φ i) Q with
    | none => simp
    | some Q' => simp [Finsupp.single_ne_zero]
  have hTr : ∀ i ∈ I, Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) T' =
      Mori.RationalMap.transformPrimeDivisor (φ i) T := fun i hi => by
    rw [hcompbind i hi, hfT', Option.bind_some]
  have hNone : ∀ i ∈ I, ∀ j ∈ I, ∀ P : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) P = none ↔
        Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ j)) P = none := by
    intro i hi j hj P
    rw [hcompbind i hi, hcompbind j hj]
    cases hP : Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap P with
    | none => simp
    | some Q => rw [Option.bind_some, Option.bind_some, hnone i hi, hnone j hj]
  set Dd : RDivisor Y := (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H with hDddef
  have hΔ'eq : Δ' = QDivisor.toRDivisor Γ₀ + Dd := add_assoc _ _ _
  have hDdc : ∀ P, Dd.coeff P = (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro P
    simp only [hDddef, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
  have hDd0 : 0 ≤ Dd := by
    intro P
    change (0 : ℝ) ≤ Dd.coeff P
    rw [hDdc]
    have := hFnn P
    have := hHnn P
    positivity
  have hDdμ : ∀ P, Dd.coeff P < μ := by
    intro P
    rw [hDdc]
    by_cases hS1 : 𝒮.coeff P = 1
    · rw [hHS' P hS1]
      have := htF P
      rw [← hFRc P] at this
      simp only [Int.cast_zero, mul_zero, add_zero]
      linarith
    · have hF0 : FR.coeff P = 0 := by
        by_contra h0; exact hS1 (h𝒮F P h0)
      have hH1 : (H.coeff P : ℝ) ≤ 1 := by
        rcases hHred P with h0 | h0 <;> rw [h0] <;> norm_num
      have haμ' : (a : ℝ) < μ₁ / 2 := haμ
      have := mul_le_of_le_one_right haR.le hH1
      rw [hF0]
      simp only [mul_zero, zero_add]
      linarith
  have hDdT : Dd.coeff T' = 0 := by rw [hDdc, hFT', hHT']; simp
  have hDdsupp : ∀ P ∈ Dd.support, P ∈ 𝒮.support ∨ P ∈ H.support := by
    intro P hP
    have hne : Dd.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    by_cases hHP : H.coeff P = 0
    · left
      have hF0 : FR.coeff P ≠ 0 := by
        intro h0; apply hne; rw [hDdc, h0, hHP]; simp
      rw [Finsupp.mem_support_iff]
      show 𝒮.coeff P ≠ 0
      rw [h𝒮F P hF0]; exact one_ne_zero
    · right; exact Finsupp.mem_support_iff.mpr hHP
  have hdisjSH : Disjoint 𝒮.support H.support := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    have h1 : 𝒮.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have h2 : H.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP'
    rcases hSred P with h0 | h0
    · exact h1 h0
    · exact h2 (hHS' P h0)
  obtain ⟨Ψ, hΨres, hΨterm⟩ := hμmain H hdisjSH (by rw [add_comm]; exact hHSsnc) Dd hDd0 hDdT
    hDdsupp hDdμ
  rw [← hΔ'eq] at hΨres
  have hsuppΔ' : ∀ P, Δ'.coeff P ≠ 0 → (H + 𝒮).coeff P ≠ 0 := by
    intro P hP
    rw [hΔ'c] at hP
    rw [DivisorWithCoeffs.coeff_add]
    by_cases hHP : H.coeff P = 0
    · have hor : Γ₀.coeff P ≠ 0 ∨ FR.coeff P ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        apply hP
        rw [hc.1, hc.2, hHP]
        simp
      rcases hor with h0 | h0
      · rw [h𝒮Γ P h0, hHP]; norm_num
      · rw [h𝒮F P h0, hHP]; norm_num
    · have h1 := hHcoeff0 P
      rcases hSred P with h | h <;> omega
  have hlsΔ' : IsLogSmooth (f ≫ sX) Δ' :=
    isLogSmooth_of_support_subset hY hsmY hKY hHSsnc (fun P => hΔ'0 P) hsuppΔ'
  have hround : DivisorWithCoeffs.roundDown Δ' = Finsupp.single T' 1 := by
    ext P
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPT : P = T'
    · subst hPT
      rw [hΔ'T]
      simp [DivisorWithCoeffs.coeff_apply]
    · show ⌊Δ'.coeff P⌋ = (Finsupp.single T' (1 : ℤ)) P
      rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      exact Int.floor_eq_zero_iff.mpr ⟨hΔ'0 P, hΔ'1 P hPT⟩
  have hratΔ' : ∀ P, ∃ q : ℚ, Δ'.coeff P = q := fun P =>
    ⟨Γ₀.coeff P + t * F.coeff P + a * (H.coeff P : ℚ), by
      rw [hΔ'c, hFRc]; push_cast; ring⟩
  have hHst : ∀ P, (P = T ∨ P ∈ S) → ∀ G,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some G → H.coeff G = 0 := by
    intro P hP G hG
    have hc := Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hXnv hY
      hf hΩ₀ hG
    have hpos := hΔpos P hP
    have h1 : 0 < Ω₀ G := lt_of_lt_of_eq hpos hc.symm
    have h2 : (QDivisor.toRDivisor Γ₀) G = Ω₀ G := by
      rw [hΓpos]
      simp [posPart_def, Finsupp.sup_apply, h1.le]
    have h3 : Γ₀.coeff G ≠ 0 := by
      intro h0
      have h4 : (QDivisor.toRDivisor Γ₀).coeff G = ((Γ₀.coeff G : ℚ) : ℝ) :=
        QDivisor.coeff_toRDivisor Γ₀ G
      change (QDivisor.toRDivisor Γ₀) G = Ω₀ G at h2
      have h5 : (QDivisor.toRDivisor Γ₀) G = 0 := by
        have : (QDivisor.toRDivisor Γ₀).coeff G = 0 := by rw [h4, h0]; simp
        exact this
      rw [h5] at h2
      linarith
    exact hHS' G (h𝒮Γ G h3)
  have hbound := fun i (hi : i ∈ I) =>
    Flips.IsCrepantBoundaryWith.smul_le_posPart_add_sub_single_le hXnv hY hf h.not_mem hΔS h.pos
      (sub_nonneg.mpr (h.le_sub i hi)) ((sub_le_self _ hA0R).trans (h.sub_le i hi))
      (h.le_coeff i hi) hΩ₀
      (by
        have e : (Finsupp.single T 1 + (Θ i - Finsupp.single T 1 - A.toRDivisor) : RDivisor X) =
            Θ i - A.toRDivisor := by abel
        rw [e]; exact hΩi i)
      hT' hFR0 hFsupp htR haR hHre hHexc hHst
  obtain ⟨Θ', hΘ'def⟩ : ∃ Θ' : ℕ → RDivisor Y, ∀ i, Θ' i =
      posPart (Ωi i) + (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H := ⟨_, fun _ => rfl⟩
  have hΘ'c : ∀ i P, (Θ' i).coeff P =
      (posPart (Ωi i)).coeff P + (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro i P
    simp only [hΘ'def, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
  have hΘ'nn : ∀ i P, 0 ≤ (Θ' i).coeff P := by
    intro i P
    rw [hΘ'c]
    have h1 : 0 ≤ (posPart (Ωi i)).coeff P := Finsupp.le_def.mp (posPart_nonneg (Ωi i)) P
    have := hFnn P
    have := hHnn P
    positivity
  have hΔ'le1 : ∀ P, Δ'.coeff P ≤ 1 := by
    intro P
    by_cases hP : P = T'
    · subst hP; rw [hΔ'T]
    · exact (hΔ'1 P hP).le
  have hΘ'le : ∀ i ∈ I, ∀ P, (Θ' i).coeff P ≤ Δ'.coeff P := by
    intro i hi P
    have h2 := Finsupp.le_def.mp (hbound i hi).2.1 P
    rw [← hΘ'def i, ← hΓpos, ← hΔ'def] at h2
    simp only [Finsupp.coe_sub, Pi.sub_apply] at h2
    have h3 : (Θ' i).coeff P = (Θ' i) P := rfl
    have h4 : Δ'.coeff P = Δ' P := rfl
    rw [h3, h4]
    linarith
  have hlsΘ' : ∀ i ∈ I, IsLogSmooth (f ≫ sX) (Θ' i) := fun i hi =>
    isLogSmooth_of_support_subset hY hsmY hKY hHSsnc (fun P => hΘ'nn i P) (fun P hP =>
      hsuppΔ' P (by
        intro h0
        apply hP
        exact le_antisymm ((hΘ'le i hi P).trans h0.le) (hΘ'nn i P)))
  have hlcΘ' : ∀ i ∈ I, Flips.IsLogCanonical (f ≫ sX) n KY (Θ' i) := fun i hi =>
    (hlsΘ' i hi).isLogCanonical (fun P => ⟨hΘ'nn i P, (hΘ'le i hi P).trans (hΔ'le1 P)⟩) hKY
  have hlcmodel : ∀ i ∈ I, BCHM.RationalMap.IsLogCanonicalModel (f ≫ sX) (sY i) (f ≫ π) (πY i)
      n KY (Θ' i) (f.toRationalMap.comp (φ i)) := by
    intro i hi
    have hpbi : Flips.IsRCartierPullback f (Divisor.toRDivisor K + (Θ i - A.toRDivisor))
        (Divisor.toRDivisor KY + Ωi i) := by
      have := (hΩi i).2.2
      rwa [hσK, hσω] at this
    have hfD : Flips.IsRCartierPullback f (Divisor.toRDivisor K + Θ i)
        ((1 : ℝ) • (Divisor.toRDivisor KY + Ωi i) + (1 : ℝ) • Apb) := by
      have e : Divisor.toRDivisor K + Θ i =
          (1 : ℝ) • (Divisor.toRDivisor K + (Θ i - A.toRDivisor)) + (1 : ℝ) • A.toRDivisor := by
        module
      rw [e]
      exact Flips.IsRCartierPullback.smul_add_smul hpbi hApb 1 1
    have hEexc : ∀ P ∈ (negPart (Ωi i)).support, Flips.IsExceptionalPrimeDivisor sX f P := by
      intro P hP
      by_contra hex
      obtain ⟨Q, hQ⟩ := exists_coeff_eq_of_not_isExceptional hXnv hY hf hn (hΩi i) hex
      have h1 := Finsupp.le_def.mp (h.le_sub i hi) Q
      have h2 : (0 : ℝ) ≤ (Finsupp.single T (1 : ℝ) : RDivisor X) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ (Θ i - A.toRDivisor).coeff Q := by
        have h4 : (Θ i - A.toRDivisor).coeff Q = Θ i Q - A.toRDivisor Q := rfl
        simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
        rw [h4]
        linarith
      have h5 : negPart (Ωi i) P = 0 := by
        have h6 : 0 ≤ (Ωi i) P := by
          have : (Ωi i).coeff P = (Ωi i) P := rfl
          rw [← this, hQ]; exact h3
        simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
          Finsupp.coe_zero, Pi.zero_apply]
        exact max_eq_right (by linarith)
      exact Finsupp.mem_support_iff.mp hP h5
    have hlin : RDivisor.RLinearlyEquivalentOver (f ≫ π)
        (Divisor.toRDivisor KY + Θ' i)
        ((1 : ℝ) • (Divisor.toRDivisor KY + Ωi i) + (1 : ℝ) • Apb + negPart (Ωi i)) := by
      refine rLinearlyEquivalentOver_of_q hlinA ?_
      rw [hΘ'def i]
      exact lin_eq_aux _ _ _ _ _ _ _ _ _ (posPart_sub_negPart (Ωi i)).symm
    exact BCHM.RationalMap.IsLogCanonicalModel.comp_of_rLinearlyEquivalentOver
      (h.isLogCanonicalModel i hi) hfP hf hfD (negPart_nonneg (Ωi i)) hEexc (hlcΘ' i hi) hlin
  have hbound' : ∀ i ∈ I, (a : ℝ) • Divisor.toRDivisor H ≤ Θ' i - Finsupp.single T' 1 ∧
      Θ' i - Finsupp.single T' 1 ≤ Δ' - Finsupp.single T' 1 ∧
      (Θ' i - Finsupp.single T' 1).support = (Δ' - Finsupp.single T' 1).support ∧
      ∀ b : ℝ, b ≤ β → b ≤ (a : ℝ) →
        (∀ G, Flips.IsExceptionalPrimeDivisor sX f G → b ≤ (t : ℝ) * FR.coeff G) →
        ∀ P ∈ (Θ' i - Finsupp.single T' 1).support,
          b ≤ (Θ' i - Finsupp.single T' 1).coeff P := by
    intro i hi
    obtain ⟨b1, b2, b3, b4⟩ := hbound i hi
    rw [← hΘ'def i] at b1 b2 b3 b4
    rw [← hΓpos, ← hΔ'def] at b2 b3
    exact ⟨b1, b2, b3, b4⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, f, inferInstance, T', a, H,
    Δ', β', Θ', ?_⟩
  refine ⟨
    { comp_eq := rfl
      isGrothendieckProjective := hfP
      isBirationalMorphism := hf
      birationalInverseTransform_eq :=
        Mori.RationalMap.transformDivisor_single_of_eq_some hT' 1
      pos := ha
      isEffective := hHeff
      isRelativelyAmpleCartier := hHamp
      coeff_eq_zero := hHT'
      pos' := hβ'pos
      isLogSmooth := hlsΔ'
      exists_rat := hratΔ'
      roundDown_eq := hround
      exists_isRestriction_isTerminalPair :=
        ⟨T'.idealSheaf.subscheme, inferInstance, hTln, hTn, inferInstance,
          T'.idealSheaf.subschemeι, inferInstance, inferInstance, Ψ,
          T'.idealSheaf.range_subschemeι, hΨres, hΨterm⟩
      support_eq := fun i hi => (hbound' i hi).2.2.1
      le_coeff := fun i hi P hP => (hbound' i hi).2.2.2 β' hβ'β hβ'a hβ'F P hP
      le_sub := fun i hi => (hbound' i hi).1
      sub_le := fun i hi => (hbound' i hi).2.1
      exists_isLogCanonicalModel := ⟨n, KY, hlcmodel⟩
      transformPrimeDivisor_eq := fun i hi => hTr i hi
      transformPrimeDivisor_eq_none_iff := fun i hi j hj P => hNone i hi j hj P },
    inferInstance, hTln, hTn, inferInstance, inferInstance, Ψ, hΨres, hΨterm⟩

end MMP.BCHM.IsPltDatum

namespace MMP.BCHM

open MMP.Mori MMP.Flips

namespace SpecialOneAux

/-- A member of the family `𝔐(V, S, A₁, 𝔉)`, bundled with its target. -/
private structure Member {X U : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) (sU : U ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (π : X ⟶ U) (V : Set (RDivisor X)) (S : Finset (Mori.PrimeDivisor X)) (A₁ : QDivisor X)
    (𝔉 : Set (Mori.PrimeDivisor X)) where
  Y : Scheme.{0}
  sY : Y ⟶ Spec (.of ℂ)
  [lnY : IsLocallyNoetherian Y]
  [nY : IsNormal Y]
  πY : Y ⟶ U
  φ : X.RationalMap Y
  mem : RationalMap.IsInSpecialFamily sX sY sU π πY V S A₁ 𝔉 φ

attribute [local instance] Member.lnY Member.nY

section

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {V : Set (RDivisor X)} {S : Finset (Mori.PrimeDivisor X)} {A₁ : QDivisor X}
    {𝔉 : Set (Mori.PrimeDivisor X)}

private theorem Member.isNormalVariety (m : Member sX sU π V S A₁ 𝔉) :
    IsNormalVariety ℂ m.sY := m.mem.isQFactorial_target.1

private theorem Member.isIntegral (m : Member sX sU π V S A₁ 𝔉) : IsIntegral m.Y :=
  m.isNormalVariety.1.toIsIntegral

private theorem isDominant_of_isBirational_aux {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    e.isDominant_toPartialMap_hom

private theorem Member.isBirational (m : Member sX sU π V S A₁ 𝔉) :
    Mori.RationalMap.IsBirational m.φ := by
  obtain ⟨n, K, B, -, -, hW⟩ := m.mem.exists_isWeakLogCanonicalModel
  exact hW.isNonPositive.isBirationalContractionOver.isBirational

private theorem Member.isDominant (m : Member sX sU π V S A₁ 𝔉) : m.φ.IsDominant :=
  isDominant_of_isBirational_aux m.isBirational

/-- Lowering the boundary of a dlt pair along a prime divisor of coefficient one gives a plt pair
with round-down `T`. -/
private theorem exists_isPurelyLogTerminal_roundDown_eq_single
    {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀) (hX : Fourfold.IsQFactorial sX)
    {T : Mori.PrimeDivisor X} (hT : 1 ≤ Δ₀.coeff T) :
    ∃ ΔT : RDivisor X, IsPurelyLogTerminal sX ΔT ∧
      DivisorWithCoeffs.roundDown ΔT = Finsupp.single T 1 := by
  classical
  haveI : PerfectField ℂ := inferInstance
  obtain ⟨n₀, K₀, hK₀, -⟩ := hΔ₀.toIsLogPair.exists_isCanonicalDivisor
  have hbd := hΔ₀.isBoundary
  set ΔT : RDivisor X := Δ₀ - (1 / 2 : ℝ) •
    (Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ₀) - Finsupp.single T (1 : ℝ)) with hΔT
  have hc : ∀ P, ΔT.coeff P =
      Δ₀.coeff P - 1 / 2 * ((⌊Δ₀.coeff P⌋ : ℝ) - if P = T then 1 else 0) := by
    intro P
    simp only [hΔT, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_roundDown, smul_eq_mul]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hT1 : Δ₀.coeff T = 1 := le_antisymm (hbd T).2 hT
  have hfl : ∀ P, (0 : ℝ) ≤ (⌊Δ₀.coeff P⌋ : ℝ) - (if P = T then 1 else 0) := by
    intro P
    by_cases hP : P = T
    · subst hP; rw [if_pos rfl, hT1]; simp
    · rw [if_neg hP, sub_zero]
      exact_mod_cast Int.floor_nonneg.2 (hbd P).1
  have hfl1 : ∀ P, (⌊Δ₀.coeff P⌋ : ℝ) ≤ Δ₀.coeff P := fun P => Int.floor_le _
  have he : ∀ P, (0 : ℝ) ≤ (if P = T then 1 else 0) := fun P => by split_ifs <;> norm_num
  have h0 : 0 ≤ ΔT := by
    intro P
    show (0 : ℝ) ≤ ΔT.coeff P
    rw [hc]
    have h1 := hfl P
    have h2 := hfl1 P
    have h3 := (hbd P).1
    have h4 := he P
    linarith
  have hle : ΔT ≤ Δ₀ := by
    intro P
    show ΔT.coeff P ≤ Δ₀.coeff P
    rw [hc]
    have h1 := hfl P
    linarith
  have hcart : IsCartierCombination (Divisor.toRDivisor K₀ + ΔT) :=
    Fourfold.IsQFactorial.isCartierCombination hX _
  have hdlt : IsDivisoriallyLogTerminal sX ΔT := hΔ₀.of_le h0 hle hK₀ hcart
  have hround : DivisorWithCoeffs.roundDown ΔT = Finsupp.single T 1 := by
    ext P
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPT : P = T
    · subst hPT
      rw [hc, hT1]
      simp [DivisorWithCoeffs.coeff_apply]
    · show ⌊ΔT.coeff P⌋ = (Finsupp.single T (1 : ℤ)) P
      rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      refine Int.floor_eq_zero_iff.mpr ⟨(h0 P : (0 : ℝ) ≤ ΔT.coeff P), ?_⟩
      rw [hc, if_neg hPT]
      have h2 := hfl1 P
      have h3 := (hbd P).1
      have h4 := (hbd P).2
      rcases h4.lt_or_eq with h5 | h5
      · have : (0 : ℝ) ≤ ⌊Δ₀.coeff P⌋ := by exact_mod_cast Int.floor_nonneg.2 h3
        linarith
      · have : ⌊Δ₀.coeff P⌋ = 1 := by rw [h5]; simp
        rw [this, h5]
        norm_num
  exact ⟨ΔT, hdlt.isPurelyLogTerminal_of_roundDown_eq_single hround, hround⟩

/-- `m'` is controlled by `m` near the transform of `T`: `φ' = φ ∘ χ` for a rational map `χ`
that is an isomorphism near `φ_* T`. -/
private def Member.Related (T : Mori.PrimeDivisor X) (m m' : Member sX sU π V S A₁ 𝔉) : Prop :=
  haveI := m.isIntegral
  haveI := m.isDominant
  ∃ (Tj : Mori.PrimeDivisor m.Y) (χ : m.Y.RationalMap m'.Y),
    Mori.RationalMap.transformPrimeDivisor m.φ T = some Tj ∧ m.φ.comp χ = m'.φ ∧
      Mori.RationalMap.IsIsoNear χ Tj.support

private theorem exists_seq_of_not_related (T : Mori.PrimeDivisor X)
    (key : ∀ s : Finset (Member sX sU π V S A₁ 𝔉), ∃ m' : Member sX sU π V S A₁ 𝔉,
      ∀ m ∈ s, ¬ m.Related T m') :
    ∃ f : ℕ → Member sX sU π V S A₁ 𝔉, ∀ i j, i < j → ¬ (f i).Related T (f j) := by
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (fun _ => True)
    (fun x y : Member sX sU π V S A₁ 𝔉 => ¬ x.Related T y) (fun s _ => by
      obtain ⟨m', hm'⟩ := key s
      exact ⟨m', trivial, hm'⟩)
  exact ⟨f, hf⟩

end

private theorem exists_related_of_seq {n : ℕ} (hn : 1 ≤ n)
    (hE : FinitenessOfModels (n - 1)) {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hXq : Fourfold.IsQFactorial sX)
    (hdim : topologicalKrullDim X = n)
    {π : X ⟶ U} [Surjective π] (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {S : Finset (Mori.PrimeDivisor X)} {T : Mori.PrimeDivisor X} (hT : T ∈ S)
    {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀)
    (hSΔ₀ : ∑ P ∈ S, Finsupp.single P (1 : ℝ) ≤ Δ₀)
    {𝔉 : Set (Mori.PrimeDivisor X)} (h𝔉 : 𝔉.Finite) (hT𝔉 : T ∉ 𝔉)
    {A₁ : QDivisor X} (hA₁ : A₁.IsEffective) (hA₁q : A₁.IsQCartier)
    (hA₁a : IsRelativelyAmple π (QDivisor.toRDivisor A₁))
    (f : ℕ → Member sX sU π V S A₁ 𝔉) :
    ∃ i j, i < j ∧ (f i).Related T (f j) := by
  classical
  haveI : PerfectField ℂ := inferInstance
  have hT1 : 1 ≤ Δ₀.coeff T := by
    have h := Finsupp.le_def.mp hSΔ₀ T
    have h' : (1 : ℝ) ≤ Δ₀ T := by
      simpa [Finsupp.finset_sum_apply, Finsupp.single_apply, hT] using h
    rwa [DivisorWithCoeffs.coeff_apply]
  obtain ⟨ΔT, hΔTplt, hΔTround⟩ := exists_isPurelyLogTerminal_roundDown_eq_single hΔ₀ hXq hT1
  have hmem : ∀ i, RationalMap.IsInSpecialFamily sX (f i).sY sU π (f i).πY V S A₁
      (↑h𝔉.toFinset : Set (Mori.PrimeDivisor X)) (f i).φ := fun i => by
    rw [Set.Finite.coe_toFinset]; exact (f i).mem
  obtain ⟨n₀, K, A, Ps, Δ, β, I, Θ, hpd⟩ := exists_isPltDatum_of_isInSpecialFamily
    (Y := fun i => (f i).Y) (sY := fun i => (f i).sY) hUp hUn hπ inferInstance hπU hXq hV hT
    hΔTplt hΔTround (𝔉 := h𝔉.toFinset) (by simpa using hT𝔉)
    (DivisorWithCoeffs.isEffective_iff_nonneg.1 hA₁) hA₁a hA₁q (πY := fun i => (f i).πY)
    (φ := fun i => (f i).φ) (fun i _ => hmem i)
  have h𝔉' : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformDivisor (f i).φ (Finsupp.single P (1 : ℝ)) = 0 ↔ P ∈ 𝔉 :=
    fun i _ P => (f i).mem.transformDivisor_single_eq_zero_iff P
  obtain ⟨X', hI', hLN', hN', hC', g, hLF', T', a, H, Δ', β', Θ', hdat, hIT, hLNT, hNT, hCT,
    hLFT, Ψ, hΨres, hΨterm⟩ := IsPltDatum.exists_isTerminalDatum_canonical hUp hUn hXq hπU hpd h𝔉'
  haveI := hI'
  haveI := hLN'
  haveI := hN'
  haveI := hC'
  haveI := hLF'
  haveI := hIT
  haveI := hLNT
  haveI := hNT
  haveI := hCT
  haveI := hLFT
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hπ' : IsGrothendieckProjective (g ≫ π) :=
    MMP.isProjective_comp hdat.isGrothendieckProjective hπ
  have hX'n : IsNormalVariety ℂ (g ≫ sX) := hdat.isLogSmooth.isLogPair.isNormalVariety
  have hdimX' : topologicalKrullDim X' = n := by
    haveI := hXq.1.1
    haveI := hX'n.1
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (g ≫ sX)
      hdat.isBirationalMorphism, hdim]
  choose q hq using hdat.exists_rat
  let Δq : QDivisor X' := Finsupp.onFinset Δ'.support q (fun P hP => by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    have := hq P
    rw [DivisorWithCoeffs.coeff_apply] at this
    have h1 : ((q P : ℚ) : ℝ) = 0 := by rw [← this, h0]
    exact_mod_cast h1)
  have hΔq : QDivisor.toRDivisor Δq = Δ' := by
    ext P
    rw [QDivisor.coeff_toRDivisor]
    have := hq P
    rw [DivisorWithCoeffs.coeff_apply] at this
    simp only [Δq, DivisorWithCoeffs.coeff_apply, Finsupp.onFinset_apply]
    exact this.symm
  obtain ⟨n', K', hlcm⟩ := hdat.exists_isLogCanonicalModel
  obtain ⟨i₀, hi₀⟩ := hpd.infinite.nonempty
  obtain rfl : n' = n := by
    have h1 := (hlcm i₀ hi₀).isLogCanonical.2.1.topologicalKrullDim_eq
    rw [h1] at hdimX'
    exact_mod_cast hdimX'
  have hnone : ∀ i ∈ I, ∀ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (f i).φ Q = none ↔ Q ∈ 𝔉 := by
    intro i hi Q
    rw [← h𝔉' i hi Q, Mori.RationalMap.transformDivisor_single]
    cases hQ : Mori.RationalMap.transformPrimeDivisor (f i).φ Q with
    | none => simp
    | some Q' => simp [Finsupp.single_ne_zero]
  haveI hYint : ∀ i, IsIntegral (f i).Y := fun i => (f i).isIntegral
  haveI : Nonempty X := ⟨g (Classical.arbitrary X')⟩
  haveI := hdat.isBirationalMorphism.isDominant
  haveI hdomY : ∀ i, (f i).φ.IsDominant := fun i => (f i).isDominant
  haveI hdomc : ∀ i, (g.toRationalMap.comp (f i).φ).IsDominant := fun i => inferInstance
  have hsep : ∀ {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}, IsNormalVariety ℂ s → Z.IsSeparated :=
    fun {Z s} hZ => by
      haveI := hZ.1
      exact ⟨by
        rw [show Limits.terminal.from Z = s ≫ Limits.terminal.from (Spec (.of ℂ)) from
          Limits.terminal.hom_ext _ _]
        infer_instance⟩
  haveI : X'.IsSeparated := hsep hX'n
  have hexcIff : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor X',
      Mori.RationalMap.IsExceptional (g.toRationalMap.comp (f i).φ) P ↔
        Mori.RationalMap.transformPrimeDivisor (g.toRationalMap.comp (f i).φ) P = none := by
    intro i hi P
    refine ⟨RationalMap.transformPrimeDivisor_eq_none_of_isExceptional, fun h => ?_⟩
    by_contra hne
    haveI : (f i).Y.IsSeparated := hsep (f i).isNormalVariety
    obtain ⟨Q, hQ⟩ := RationalMap.exists_transformPrimeDivisor_eq_some_of_not_isExceptional
      (hlcm i hi).isBirationalContractionOver.isBirational hne
    rw [hQ] at h
    exact Option.some_ne_none _ h
  obtain ⟨i, hi, j, hj, hij, Ti, χ, hTi, hχ, hiso⟩ :=
    FinitenessOfModels.exists_isIsoNear_of_isLogCanonicalModel (X := X') (sX := g ≫ sX) hn hE
      hUn hUp hdimX' (π := g ≫ π) hπ' (by rw [Category.assoc, hπU]) (T := T') hdat.pos
      (H := H) (DivisorWithCoeffs.isEffective_iff_nonneg.1 hdat.isEffective)
      hdat.isRelativelyAmpleCartier hdat.coeff_eq_zero (Δ := Δq)
      (by rw [hΔq]; exact hdat.isLogSmooth) (by rw [hΔq]; exact hdat.roundDown_eq)
      ⟨Ψ, by rw [hΔq]; exact hΨres, hΨterm⟩ hdat.pos' hpd.infinite hpd.pos_of_mem
      (Θ := Θ') (fun i hi => by rw [hΔq]; exact hdat.support_eq i hi) hdat.le_coeff hdat.le_sub
      (fun i hi => by rw [hΔq]; exact hdat.sub_le i hi) (Y := fun i => (f i).Y)
      (sY := fun i => (f i).sY) (πY := fun i => (f i).πY)
      (fun i _ => (f i).mem.comp_eq_target) (K := K') (φ := fun i => g.toRationalMap.comp (f i).φ)
      hlcm (fun i _ => (f i).mem.isQFactorial_target)
      (fun i hi h0 => by
        rw [hdat.transformPrimeDivisor_eq i hi] at h0
        exact hT𝔉 ((hnone i hi T).1 h0))
      (fun i hi j hj P => (hexcIff i hi P).trans
        ((hdat.transformPrimeDivisor_eq_none_iff i hi j hj P).trans (hexcIff j hj P).symm))
  have hTi' : Mori.RationalMap.transformPrimeDivisor (f i).φ T = some Ti := by
    rw [← hdat.transformPrimeDivisor_eq i hi]; exact hTi
  have hχ' : (f i).φ.comp χ = (f j).φ := by
    refine RationalMap.comp_left_cancel (f := g.toRationalMap)
      (h := Mori.RationalMap.IsBirational.inverse hdat.isBirationalMorphism)
      (Mori.RationalMap.IsBirational.isInverse_inverse hdat.isBirationalMorphism) _ _ ?_
    rw [← Scheme.RationalMap.comp_assoc]
    exact hχ
  refine ⟨i, j, hij, ?_⟩
  unfold Member.Related
  exact ⟨Ti, χ, hTi', hχ', hiso⟩

end SpecialOneAux

/-- **Special finiteness for one component and one exceptional set.** If finiteness of models
holds in dimension `n - 1` (`n ≥ 1`), `U` is a normal projective complex variety, `π : X ⟶ U` a
surjective projective morphism from a `ℚ`-factorial normal variety of dimension `n`, `V` a
rational affine subspace of the `ℝ`-divisors on `X`, `S` a finite set of prime divisors with
`T ∈ S`, `(X, Δ₀)` a dlt pair with `∑_{P ∈ S} P ≤ Δ₀`, `𝔉` a finite set of prime divisors with
`T ∉ 𝔉`, and `A₁ ≥ 0` a `π`-ample `ℚ`-Cartier `ℚ`-divisor, then there are finitely many
`φ^j : X ⤏ Y_j` in `𝔐(V, S, A₁, 𝔉)` such that every `φ : X ⤏ Y` in `𝔐(V, S, A₁, 𝔉)` satisfies,
for some `j`, that `χ = φ ∘ (φ^j)⁻¹` (the rational map with `χ ∘ φ^j = φ`) is an isomorphism
near the prime divisor `φ^j_* T`. -/
@[mmp "lem_bsl_special_one"]
public theorem FinitenessOfModels.exists_isIsoNear_of_isInSpecialFamily {n : ℕ} (hn : 1 ≤ n)
    (hE : FinitenessOfModels (n - 1)) {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hXq : Fourfold.IsQFactorial sX)
    (hdim : topologicalKrullDim X = n)
    {π : X ⟶ U} [Surjective π] (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {S : Finset (Mori.PrimeDivisor X)} {T : Mori.PrimeDivisor X} (hT : T ∈ S)
    {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀)
    (hSΔ₀ : ∑ P ∈ S, Finsupp.single P (1 : ℝ) ≤ Δ₀)
    {𝔉 : Set (Mori.PrimeDivisor X)} (h𝔉 : 𝔉.Finite) (hT𝔉 : T ∉ 𝔉)
    {A₁ : QDivisor X} (hA₁ : A₁.IsEffective) (hA₁q : A₁.IsQCartier)
    (hA₁a : IsRelativelyAmple π (QDivisor.toRDivisor A₁)) :
    ∃ (k : ℕ) (Y : Fin k → Scheme.{0}) (sY : ∀ j, Y j ⟶ Spec (.of ℂ))
      (_ : ∀ j, IsLocallyNoetherian (Y j)) (_ : ∀ j, IsNormal (Y j)) (_ : ∀ j, Nonempty (Y j))
      (πY : ∀ j, Y j ⟶ U) (φ : ∀ j, X.RationalMap (Y j)) (_ : ∀ j, (φ j).IsDominant),
      (∀ j, RationalMap.IsInSpecialFamily sX (sY j) sU π (πY j) V S A₁ 𝔉 (φ j)) ∧
      ∀ (Y' : Scheme.{0}) (sY' : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
        (πY' : Y' ⟶ U) (φ' : X.RationalMap Y'),
        RationalMap.IsInSpecialFamily sX sY' sU π πY' V S A₁ 𝔉 φ' →
        ∃ (j : Fin k) (Tj : Mori.PrimeDivisor (Y j)) (χ : (Y j).RationalMap Y'),
          Mori.RationalMap.transformPrimeDivisor (φ j) T = some Tj ∧ (φ j).comp χ = φ' ∧
          Mori.RationalMap.IsIsoNear χ Tj.support := by
  classical
  by_contra hcon
  have key : ∀ s : Finset (SpecialOneAux.Member sX sU π V S A₁ 𝔉),
      ∃ m' : SpecialOneAux.Member sX sU π V S A₁ 𝔉, ∀ m ∈ s, ¬ m.Related T m' := by
    intro s
    by_contra hs
    push Not at hs
    apply hcon
    refine ⟨s.card, fun j => (s.equivFin.symm j).1.Y, fun j => (s.equivFin.symm j).1.sY,
      fun j => (s.equivFin.symm j).1.lnY, fun j => (s.equivFin.symm j).1.nY,
      fun j => haveI := (s.equivFin.symm j).1.isIntegral; inferInstance,
      fun j => (s.equivFin.symm j).1.πY, fun j => (s.equivFin.symm j).1.φ,
      fun j => (s.equivFin.symm j).1.isDominant, fun j => (s.equivFin.symm j).1.mem, ?_⟩
    intro Y' sY' _ _ πY' φ' hφ'
    obtain ⟨m, hm, hrel⟩ := hs ⟨Y', sY', πY', φ', hφ'⟩
    obtain ⟨j, hj⟩ : ∃ j, (s.equivFin.symm j).1 = m := ⟨s.equivFin ⟨m, hm⟩, by simp⟩
    subst hj
    obtain ⟨Tj, χ, h1, h2, h3⟩ := hrel
    exact ⟨j, Tj, χ, h1, h2, h3⟩
  obtain ⟨f, hf⟩ := SpecialOneAux.exists_seq_of_not_related T key
  obtain ⟨i, j, hij, hrel⟩ := SpecialOneAux.exists_related_of_seq hn hE hUn hUp hXq hdim hπ hπU
    hV hT hΔ₀ hSΔ₀ h𝔉 hT𝔉 hA₁ hA₁q hA₁a f
  exact hf i j hij hrel

end MMP.BCHM
