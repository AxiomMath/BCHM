module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
# Kawamata log terminality is open in effective `ℝ`-Cartier directions

Let `(X, Δ)` be a klt pair over a field of characteristic zero and `B ≥ 0` an `ℝ`-Cartier
divisor on `X`. Then there is `t₀ > 0` such that `(X, Δ + t B)` is klt for every
`0 ≤ t ≤ t₀`. On a log resolution `f : Y ⟶ X` of `(X, Supp Δ ∪ Supp B)`, write
`K_Y + Γ_t = f^*(K_X + Δ + t B)`, so that `Γ_t = Γ_0 + t f^* B` has its support in a fixed finite
set of prime divisors. The coefficients of `Γ_0` are `< 1` since `(X, Δ)` is klt, and those of
`Γ_t` are affine in `t`, hence remain `< 1` for small `t ≥ 0`; one log resolution then suffices
to test the klt property of `(X, Δ + t B)`.

## Main results

* `IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_add_smul`: klt is preserved by
  adding a small nonnegative multiple of an effective `ℝ`-Cartier divisor.

## Implementation notes

The klt property is computed with a fixed canonical divisor `K` of `X`, used both for `Δ` and for
`Δ + t B`. The base field `k` is any field of characteristic zero rather than `ℂ`; this is what the
existence of log resolutions requires, and it makes `k` perfect, so that log discrepancies are well
defined. The `ℝ`-Cartier hypothesis on `B` makes `K + Δ + t B = (K + Δ) + t B` `ℝ`-Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- Finitely many positive reals have a positive common lower bound. -/
private theorem exists_pos_le_of_forall_pos_klt_open {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (h : ∀ i ∈ T, 0 < ε i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, δ ≤ ε i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, hδT⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (ε a), lt_min hδ (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδT i hi)

/-- A sub-divisor of a reduced snc divisor, cut out by a predicate on the components, is snc. -/
private theorem isSNCDivisor_filter_klt_open {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} {G : Divisor Y} (hG : IsSNCDivisor sY G)
    (p : Mori.PrimeDivisor Y → Prop) [DecidablePred p] : IsSNCDivisor sY (Finsupp.filter p G) := by
  obtain ⟨h01, hsm, hloc⟩ := hG
  have hsub : ∀ E ∈ (Finsupp.filter p G).support, E ∈ G.support := fun E hE => by
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hE
    rw [Finsupp.mem_support_iff]
    split_ifs at hE with h
    · exact hE
    · exact absurd rfl hE
  refine ⟨fun E => ?_, fun E hE => hsm E (hsub E hE), ?_⟩
  · have := h01 E
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply] at this ⊢
    by_cases hp : p E
    · rw [if_pos hp]; exact this
    · rw [if_neg hp]; exact Or.inl rfl
  · intro x hx
    obtain ⟨n, z, j, hreg, hinj, hspan⟩ := hloc x hx
    refine ⟨n, z, fun E => j ⟨E.1, hsub E.1 E.2.1, E.2.2⟩, hreg, ?_,
      fun E => hspan ⟨E.1, hsub E.1 E.2.1, E.2.2⟩⟩
    intro E E' hEE'
    have := hinj hEE'
    exact Subtype.ext (by simpa using congrArg Subtype.val this)

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional_klt_open (hX : IsNormalVariety k sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X,
      ∀ (D : DivisorWithCoeffs ℝ X), birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- Every prime divisor `Q` of `X` has a strict transform `E` on `Y`, which is not exceptional. -/
private theorem exists_strictTransform_klt_open (hX : IsNormalVariety k sX) {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) (Q : Mori.PrimeDivisor X) :
    ∃ E : Mori.PrimeDivisor Y, ¬ IsExceptionalPrimeDivisor sX f E ∧
      ∀ D : RDivisor X, birationalInverseTransform f hf D E = D Q := by
  obtain ⟨E, hE, -⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
    hX hY hf Q
  have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE
  refine ⟨E, ?_, fun D => ?_⟩
  · rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX
      hY hf E, hE, Q.coheight_genericPoint]
    norm_num
  · have : IsIntegral Y := hY.1.toIsIntegral
    have : IsSeparated sX := hX.1.toIsSeparated
    have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
    have : IsSeparated (X ↘ ⊤_ Scheme) := by
      rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    have : IsSeparated (Y ↘ ⊤_ Scheme) := by
      rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hinv
      (fun Q' hQ' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
          (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hinv))) D

/-- A log resolution of `(X, D)` is a log resolution of every boundary `D'` supported in the
support of `D`. -/
private theorem isLogResolution_of_support_subset_klt_open (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D D' : RDivisor X} (hD' : IsBoundary D')
    (hsub : D'.support ⊆ D.support) {Y : Scheme.{u}} {h : Y ⟶ X}
    (hh : IsLogResolution sX D h) : IsLogResolution sX D' h := by
  classical
  obtain ⟨hlv, hXv', hsm, hp, hf, G, hG01, hGiff, hsnc⟩ := hh
  haveI : IsIntegral Y := hXv'.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sX) := hXv'.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sX)
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsProper h := hp
  have hY : IsNormalVariety k (h ≫ sX) := ⟨hXv', inferInstance⟩
  have hcond : ∀ E, (birationalInverseTransform h hf D').coeff E ≠ 0 ∨
      IsExceptionalPrimeDivisor sX h E →
      (birationalInverseTransform h hf D).coeff E ≠ 0 ∨ IsExceptionalPrimeDivisor sX h E := by
    intro E hE
    by_cases hex : IsExceptionalPrimeDivisor sX h E
    · exact Or.inr hex
    · obtain ⟨P, hP⟩ := exists_strictTransform_of_not_isExceptional_klt_open hX hn h hY hf hex
      refine Or.inl ?_
      rcases hE with hE | hE
      · have h1 : D' P ≠ 0 := by
          have := hP D'
          rw [DivisorWithCoeffs.coeff_apply] at hE
          rwa [this] at hE
        have h2 : D P ≠ 0 := Finsupp.mem_support_iff.mp (hsub (Finsupp.mem_support_iff.mpr h1))
        rw [DivisorWithCoeffs.coeff_apply, hP D]
        exact h2
      · exact absurd hE hex
  obtain ⟨cond, hcd⟩ : ∃ cond : Mori.PrimeDivisor Y → Prop, ∀ E, cond E ↔
      ((birationalInverseTransform h hf D').coeff E ≠ 0 ∨ IsExceptionalPrimeDivisor sX h E) :=
    ⟨_, fun _ => Iff.rfl⟩
  haveI : DecidablePred cond := Classical.decPred _
  refine ⟨⟨hlv.isNormalVariety, hD'⟩, hXv', hsm, hp, hf, Finsupp.filter cond G, fun P => ?_,
    fun P => ?_, ?_⟩
  · have := hG01 P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply] at this ⊢
    by_cases hp : cond P
    · rw [if_pos hp]; exact this
    · rw [if_neg hp]; exact Or.inl rfl
  · simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply]
    by_cases hp : cond P
    · rw [if_pos hp]
      exact ⟨fun _ => (hcd P).mp hp, fun _ => (hGiff P).mpr (hcond P ((hcd P).mp hp))⟩
    · rw [if_neg hp]
      exact ⟨fun h0 => absurd h0 (by simp), fun h1 => absurd ((hcd P).mpr h1) hp⟩
  · exact isSNCDivisor_filter_klt_open hsnc _

/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y` with
`f_* div_Y(f^*ω) = div_X(ω)`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback_klt_open [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0), ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f ω) = P.ordForm ω
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω

/-- At a non-exceptional prime divisor `P` of `Y`, the coefficient of the crepant pull-back `Γ`
of `Θ` is the coefficient of the strict transform of `Θ`. -/
private theorem coeff_crepant_eq_birationalInverseTransform_klt_open [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    Γ.coeff P = (birationalInverseTransform f hf Θ).coeff P := by
  classical
  obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Θ ω hω0 hK hKΘ f hY hf
  have hGG := IsRCartierPullback.eq f hGP' hΓ
  have hPEx : P ∉ Ex := fun h => hP ((hEx P).mp h)
  have hsum0 : (∑ E ∈ Ex, Finsupp.single E (aE E)) P = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPEx hE
  have h := DFunLike.congr_fun hform P
  simp only [Finsupp.add_apply, hsum0, add_zero, hGG] at h
  change Γ P = (birationalInverseTransform f hf Θ) P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) +
    (birationalInverseTransform f hf Θ) P =
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + Γ P at h
  linarith

end Geometry

/-- A real multiple of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_smul_klt_open {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D) (a : ℝ) :
    IsCartierCombination (a • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  refine ⟨m, fun j => a * r j, L, hL, ?_⟩
  simp [Finset.smul_sum, smul_smul]

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add_klt_open {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp

/-- **klt is open in effective `ℝ`-Cartier directions.** Let `(X, Δ)` be a klt pair over a field
`k` of characteristic zero, computed with a canonical divisor `K`, and `B ≥ 0` an `ℝ`-Cartier
divisor on `X`. Then there is `t₀ > 0` such that `(X, Δ + t B)` is klt for all `0 ≤ t ≤ t₀`. -/
@[mmp "lem_bcv_klt_open"]
public theorem IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_add_smul
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    {B : RDivisor X} (hB : B.IsEffective) (hBC : IsCartierCombination B) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) t₀, IsKawamataLogTerminal sX n K (Δ + t • B) := by
  classical
  obtain ⟨hlv, hK, hKΔ, -⟩ := id hklt
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  have hn := hK.topologicalKrullDim_eq
  have hB0 : ∀ P, 0 ≤ B.coeff P := fun P => DivisorWithCoeffs.isEffective_iff_nonneg.1 hB P
  let S : Finset (Mori.PrimeDivisor X) := Δ.support ∪ B.support
  let G₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hG₀ : ∀ P, G₀ P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [G₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hG₀b : IsBoundary G₀ := fun P => by
    change 0 ≤ G₀ P ∧ G₀ P ≤ 1
    rw [hG₀]
    split_ifs <;> norm_num
  obtain ⟨Y, f, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  obtain ⟨-, hYvar, hYsm, hfp, hf, -⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hf.isDominant
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_klt_open hX hω0 hK f hY hf
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω)
  obtain ⟨G, hG⟩ := (existsUnique_isRCartierPullback f hKΔ).exists
  obtain ⟨H', hH'⟩ := (existsUnique_isRCartierPullback f hBC).exists
  have hΓ₀ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor KY + (G - Divisor.toRDivisor KY)) := by
    simpa only [add_sub_cancel] using hG
  have hΓ₀lt : ∀ E, (G - Divisor.toRDivisor KY).coeff E < 1 := fun E =>
    hklt.coeff_lt_one_of_isRCartierPullback f hY hf hKY hpush hΓ₀ E
  set Γ₀ : RDivisor Y := G - Divisor.toRDivisor KY
  have hH'nn : ∀ E, 0 ≤ H'.coeff E := fun E =>
    IsRCartierPullback.coeff_nonneg_of_preimage (O := ⊤) hH' (fun P _ => hB0 P) E
      (by simpa using E.support_nonempty)
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ E, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      Γ₀.coeff E + t * H'.coeff E < 1 := by
    obtain ⟨δ, hδ, hδT⟩ := exists_pos_le_of_forall_pos_klt_open H'.support
      (fun E => (1 - Γ₀.coeff E) / (2 * H'.coeff E)) (fun E hE => by
        have hpos : 0 < H'.coeff E := lt_of_le_of_ne (hH'nn E)
          (Ne.symm (Finsupp.mem_support_iff.mp hE))
        exact div_pos (by linarith [hΓ₀lt E]) (by linarith))
    refine ⟨δ, hδ, fun E t ht0 htδ => ?_⟩
    rcases (hH'nn E).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, add_zero]
      exact hΓ₀lt E
    · have h1 := hδT E (Finsupp.mem_support_iff.mpr h0.ne')
      rw [le_div_iff₀ (by linarith)] at h1
      have h2 : t * H'.coeff E ≤ δ * H'.coeff E := mul_le_mul_of_nonneg_right htδ h0.le
      linarith [hΓ₀lt E]
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨ht0, htδ⟩ := ht
  have hKt : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + (Δ + t • B)) := by
    rw [← add_assoc]
    exact isCartierCombination_add_klt_open hKΔ (isCartierCombination_smul_klt_open hBC t)
  have hΓt : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + (Δ + t • B))
      (Divisor.toRDivisor KY + (Γ₀ + t • H')) := by
    have h := IsRCartierPullback.smul_add_smul hΓ₀ hH' 1 t
    convert h using 1
    · simp [add_assoc]
    · simp [add_assoc]
  have hcoeffΓ : ∀ E, (Γ₀ + t • H').coeff E = Γ₀.coeff E + t * H'.coeff E := fun E => by
    simp [DivisorWithCoeffs.coeff_apply]
  have hcoeffΔ : ∀ Q, (Δ + t • B).coeff Q = Δ.coeff Q + t * B.coeff Q := fun Q => by
    simp [DivisorWithCoeffs.coeff_apply]
  have hlt : ∀ E, (Γ₀ + t • H').coeff E < 1 := fun E => by
    rw [hcoeffΓ]
    exact hδm E t ht0 htδ
  have hbd : IsBoundary (Δ + t • B) := by
    intro Q
    obtain ⟨E, hEx, hEQ⟩ := exists_strictTransform_klt_open hX hY hf Q
    have h1 := coeff_crepant_eq_birationalInverseTransform_klt_open hX hω0 hK hKt f hY hf hΓt hEx
    have h2 : (Δ + t • B).coeff Q = (Γ₀ + t • H').coeff E := by
      rw [h1]
      simp only [DivisorWithCoeffs.coeff_apply]
      exact (hEQ _).symm
    refine ⟨?_, ?_⟩
    · rw [hcoeffΔ]
      exact add_nonneg (hlv.isBoundary Q).1 (mul_nonneg ht0 (hB0 Q))
    · rw [h2]
      exact (hlt E).le
  have hsub : (Δ + t • B).support ⊆ G₀.support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    have hPS : P ∈ S := by
      by_contra hPS
      apply hP
      have h1 : Δ.coeff P = 0 := by
        by_contra h
        exact hPS (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
      have h2 : B.coeff P = 0 := by
        by_contra h
        exact hPS (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
      have := hcoeffΔ P
      rw [h1, h2] at this
      simpa [DivisorWithCoeffs.coeff_apply] using this
    rw [hG₀, if_pos hPS]
    exact one_ne_zero
  have hres' : IsLogResolution sX (Δ + t • B) f :=
    isLogResolution_of_support_subset_klt_open hX hn hbd hsub hres
  exact hres'.isKawamataLogTerminal_of_forall_coeff_lt_one hK hKt hKY hpush hΓt hlt

end MMP.Flips
