module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.Plt.TestedOnOneResolution
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PullbackCoefficientAffine
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.TerminalThreefoldEchoFinite
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
# Purely log terminal is open in the coefficients on a fixed support

Let `(X, Δ)` be a plt pair on a `ℚ`-factorial variety `X` over a field of characteristic zero,
with `⌊Δ⌋ = T` a prime divisor, and let `𝒫` be a finite set of prime divisors of `X` containing
every component of `Δ`. Then there is `δ > 0` such that every `ℝ`-divisor
`Δ' = T + ∑_{P ∈ 𝒫 \ {T}} c_P P` with `c_P ≥ 0` and `|c_P - coeff_P Δ| < δ` is again plt with
`⌊Δ'⌋ = T`.

On a `ℚ`-factorial variety every `ℝ`-divisor is `ℝ`-Cartier, so `(X, Δ')` is a log pair once
`Δ'` is a boundary. On a log resolution `f : Y → X` of `(X, ∑_{P ∈ 𝒫} P)` the coefficients of
the crepant pull-back of `Δ'` along the `f`-exceptional divisors are affine in the `c_P` and are
`< 1` at `Δ' = Δ`, so these coefficients stay `< 1` for `c_P` close to `coeff_P Δ`. Since plt can
be read off the log resolution `f`, the pair `(X, Δ')` is plt.

## Main results

* `IsPurelyLogTerminal.exists_pos_isPurelyLogTerminal`: there is `δ > 0` such that every
  `ℝ`-divisor `Δ'` supported in `𝒫` with `coeff_T Δ' = 1`, and with `0 ≤ coeff_P Δ'` and
  `|coeff_P Δ' - coeff_P Δ| < δ` for `P ∈ 𝒫 \ {T}`, is plt with `⌊Δ'⌋ = T`.

## Implementation notes

The divisors `Δ' = T + ∑_{P ∈ 𝒫 \ {T}} c_P P` with `c_P ≥ 0` are exactly the `ℝ`-divisors
`Δ'` supported in `𝒫` with `coeff_T Δ' = 1` and `coeff_P Δ' ≥ 0` for `P ∈ 𝒫`, `P ≠ T`, and
these are the `Δ'` over which `IsPurelyLogTerminal.exists_pos_isPurelyLogTerminal` quantifies.
The hypothesis `T ∈ 𝒫` is omitted, since it follows from `coeff_T Δ = 1` and `supp Δ ⊆ 𝒫`. The
prime divisor `T` enters as `Finsupp.single T 1`, and `⌊Δ⌋ = T` is
`Mori.DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- A finite family of positive reals has a common lower bound `c`, positive and at most `1`. -/
private theorem exists_pos_le_finset' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc1, hc⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨min c (f i), lt_min hc0 (hf i (Finset.mem_insert_self i s)),
      (min_le_left _ _).trans hc1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc j hj)

/-- A sub-divisor of a reduced snc divisor, cut out by a predicate on the components, is snc. -/
private theorem isSNCDivisor_filter {k : Type u} [Field k] {Y : Scheme.{u}}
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

section LogRes

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional' (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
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

/-- A log resolution of `(X, D)` is a log resolution of every boundary `D'` supported in the
support of `D`. -/
private theorem isLogResolution_of_support_subset (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D D' : RDivisor X} (hD' : IsBoundary D')
    (hsub : D'.support ⊆ D.support) {Y : Scheme.{u}} {h : Y ⟶ X}
    (hh : MMP.Flips.IsLogResolution sX D h) : MMP.Flips.IsLogResolution sX D' h := by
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
    · obtain ⟨P, hP⟩ := exists_strictTransform_of_not_isExceptional' hX hn h hY hf hex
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
  · exact isSNCDivisor_filter hsnc _

end LogRes

/-- The `ℝ`-divisors supported in a finite set of prime divisors form a rational affine
subspace. -/
private theorem isRationalAffineSubspace_support_subset {X : Scheme.{u}}
    (Ps : Finset (Mori.PrimeDivisor X)) :
    RDivisor.IsRationalAffineSubspace {Γ : RDivisor X | Γ.support ⊆ Ps} := by
  classical
  let e := Ps.equivFin
  refine ⟨Ps.card, 0, fun i => Finsupp.single (e.symm i : Mori.PrimeDivisor X) (1 : ℚ), ?_⟩
  have key : ∀ (t : Fin Ps.card → ℝ) (P : Mori.PrimeDivisor X),
      (QDivisor.toRDivisor (0 : QDivisor X) + ∑ i, t i •
        QDivisor.toRDivisor (Finsupp.single (e.symm i : Mori.PrimeDivisor X) (1 : ℚ)) : RDivisor X) P
        = if hP : P ∈ Ps then t (e ⟨P, hP⟩) else 0 := by
    intro t P
    have h1 : ∀ i, (QDivisor.toRDivisor (Finsupp.single (e.symm i : Mori.PrimeDivisor X) (1 : ℚ)) :
        RDivisor X) P = if (e.symm i : Mori.PrimeDivisor X) = P then 1 else 0 := by
      intro i
      change ((Finsupp.single (e.symm i : Mori.PrimeDivisor X) (1 : ℚ) P : ℚ) : ℝ) = _
      rw [Finsupp.single_apply]
      split_ifs <;> simp
    have h0 : (QDivisor.toRDivisor (0 : QDivisor X) : RDivisor X) P = 0 := by
      have := QDivisor.coeff_toRDivisor (0 : QDivisor X) P
      simpa using this
    rw [Finsupp.add_apply, h0, zero_add, Finsupp.finset_sum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, h1]
    by_cases hP : P ∈ Ps
    · rw [dif_pos hP, Finset.sum_eq_single (e ⟨P, hP⟩)]
      · simp
      · intro i _ hi
        rw [if_neg, mul_zero]
        intro hEq
        apply hi
        rw [← e.symm_apply_eq]
        exact Subtype.ext hEq
      · simp
    · rw [dif_neg hP]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg, mul_zero]
      intro hEq
      exact hP (hEq ▸ (e.symm i).2)
  ext Γ
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro hΓ
    refine ⟨fun i => Γ (e.symm i), ?_⟩
    ext P
    rw [DivisorWithCoeffs.coeff_apply, key]
    by_cases hP : P ∈ Ps
    · rw [dif_pos hP]; simp; rfl
    · rw [dif_neg hP]
      by_contra hne
      exact hP (hΓ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  · rintro ⟨t, rfl⟩ P hP
    rw [Finsupp.mem_support_iff, key] at hP
    by_contra hPs
    rw [dif_neg hPs] at hP
    exact hP rfl

end Aux

/-- **plt is open in the coefficients on a fixed support.** Let `(X, Δ)` be a plt pair on a
`ℚ`-factorial variety over a field of characteristic zero with `⌊Δ⌋ = T` a prime divisor, and
let `Ps` be a finite set of prime divisors containing every component of `Δ`. Then there is
`δ > 0` such that every `ℝ`-divisor `Δ'` supported in `Ps` with `coeff_T Δ' = 1` and, for
`P ∈ Ps \ {T}`, `0 ≤ coeff_P Δ'` and `|coeff_P Δ' - coeff_P Δ| < δ`, is plt with `⌊Δ'⌋ = T`. -/
@[mmp "lem_bsl_plt_open"]
public theorem IsPurelyLogTerminal.exists_pos_isPurelyLogTerminal {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Δ : RDivisor X}
    (hΔ : IsPurelyLogTerminal sX Δ) (hX : MMP.Fourfold.IsQFactorial sX)
    {T : Mori.PrimeDivisor X} (hT : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1)
    {Ps : Finset (Mori.PrimeDivisor X)} (hΔPs : Δ.support ⊆ Ps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Δ' : RDivisor X, Δ'.support ⊆ Ps → Δ'.coeff T = 1 →
      (∀ P ∈ Ps, P ≠ T → 0 ≤ Δ'.coeff P ∧ |Δ'.coeff P - Δ.coeff P| < δ) →
      IsPurelyLogTerminal sX Δ' ∧ DivisorWithCoeffs.roundDown Δ' = Finsupp.single T 1 := by
  classical
  haveI : PerfectField k := PerfectField.ofCharZero
  have hXn : IsNormalVariety k sX := hΔ.isNormalVariety
  obtain ⟨n, K₀, hK₀, -⟩ := hΔ.exists_isCanonicalDivisor
  have hn : topologicalKrullDim X = n := hK₀.topologicalKrullDim_eq
  have hbd := hΔ.isBoundary
  have hfl : ∀ P, ⌊Δ.coeff P⌋ = if P = T then 1 else 0 := by
    intro P
    have := congrArg (fun D : Divisor X => D.coeff P) hT
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hΔT : Δ.coeff T = 1 := by
    have h1 := hfl T
    rw [if_pos rfl] at h1
    have := (Int.floor_eq_iff.mp h1).1
    exact le_antisymm (hbd T).2 (by simpa using this)
  have hΔlt : ∀ P, P ≠ T → Δ.coeff P < 1 := by
    intro P hP
    have h1 := hfl P
    rw [if_neg hP] at h1
    have := (Int.floor_eq_iff.mp h1).2
    simpa using this
  set D₀ : RDivisor X := ∑ P ∈ Ps, Finsupp.single P 1 with hD₀
  have hD₀c : ∀ P, D₀.coeff P = if P ∈ Ps then 1 else 0 := by
    intro P
    simp only [hD₀, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
    simp [Finset.sum_ite_eq']
  have hbd₀ : IsBoundary D₀ := by
    intro P
    rw [hD₀c]
    split_ifs <;> simp
  have hPsD₀ : ∀ D' : RDivisor X, D'.support ⊆ Ps → D'.support ⊆ D₀.support := by
    intro D' hD' P hP
    have hPs := hD' hP
    rw [Finsupp.mem_support_iff]
    have := hD₀c P
    rw [DivisorWithCoeffs.coeff_apply, if_pos hPs] at this
    rw [this]
    exact one_ne_zero
  obtain ⟨X', h, hh₀, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hXn D₀ hbd₀
  obtain ⟨hlv, hXv', hsm, hp, hf, G, hG01, hGiff, hsnc⟩ := id hh₀
  haveI : IsProper h := hp
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsIntegral X' := hXv'.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sX) := hXv'.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sX)
  haveI : CompactSpace X' := hXv'.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant h := hf.isDominant
  have hY : IsNormalVariety k (h ≫ sX) := ⟨hXv', inferInstance⟩
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hK₀
  obtain rfl : divisorOfForm ω = K₀ := DivisorWithCoeffs.ext' hω
  have hQc : ∀ D : RDivisor X, IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D) :=
    fun D => hX.isCartierCombination (K := ℝ) _
  obtain ⟨hKY, hpush⟩ :=
    MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback
      hXn hω0 hK₀ h hY hf
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' h
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK₀.topologicalKrullDim_eq) hω0
  choose Gp hGp using fun D : RDivisor X => (existsUnique_isRCartierPullback h (hQc D)).exists
  set KY := divisorOfForm (pullbackRationalPluriForms sX h ω) with hKYdef
  have hΓp : ∀ D : RDivisor X, IsRCartierPullback h (Divisor.toRDivisor (divisorOfForm ω) + D)
      (Divisor.toRDivisor KY + (Gp D - Divisor.toRDivisor KY)) := by
    intro D
    rw [add_sub_cancel]
    exact hGp D
  have hΓ1 : ∀ E : Mori.PrimeDivisor X', IsExceptionalPrimeDivisor sX h E →
      (Gp Δ - Divisor.toRDivisor KY).coeff E < 1 := by
    intro E hE
    obtain ⟨hY', hf', hp', hex⟩ := hE
    have hKDY : IsCartierCombination (Divisor.toRDivisor KY + (Gp Δ - Divisor.toRDivisor KY)) := by
      obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓp Δ
      refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
      rw [heq]
      simp only [toRDivisor_eq_mapCoeffs]
    let ER : ProperDivisorOver k (h ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 X'))⟩
    have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
      change E.divisorialValuation (functionFieldMap (𝟙 X') φ) = _
      rw [functionFieldMap_id_apply]
    have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY E
    rw [← hER] at h1
    have h2 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq h hf hXn hK₀ hKY
      hpush (hΓp Δ) h1.2.2.1 _).mpr h1
    let EX : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨X', h, hY, hf, E⟩ hp
    have hEXv : EX.valuation = E.divisorialValuation.comap (functionFieldMap h) :=
      Valuation.ext fun φ => rfl
    rw [hER, ← hEXv] at h2
    have := hΔ.logDiscrepancy_pos n (divisorOfForm ω) EX hex _ ⟨_, h2, rfl⟩
    linarith
  have hW := isRationalAffineSubspace_support_subset Ps
  have haff : ∀ E : Mori.PrimeDivisor X', ∃ (a : Mori.PrimeDivisor X → ℚ) (c : ℚ),
      ∀ Γ ∈ {Γ : RDivisor X | Γ.support ⊆ Ps}, ∀ G' : RDivisor X',
        IsRCartierPullback h (Divisor.toRDivisor (divisorOfForm ω) + Γ) G' →
          (G' - Divisor.toRDivisor KY).coeff E = ∑ P ∈ Ps, (a P : ℝ) * Γ.coeff P + c :=
    fun E => RDivisor.IsRationalAffineSubspace.exists_rat_coeff_isRCartierPullback_sub_eq hW
      (fun Γ hΓ => hΓ) (divisorOfForm ω) (fun Γ _ => hQc Γ) h KY E
  choose a c hac using haff
  set Exc : Finset (Mori.PrimeDivisor X') :=
    G.support.filter (fun E => IsExceptionalPrimeDivisor sX h E) with hExc
  have hExcmem : ∀ E, IsExceptionalPrimeDivisor sX h E → E ∈ Exc := by
    intro E hE
    rw [hExc, Finset.mem_filter, Finsupp.mem_support_iff]
    refine ⟨?_, hE⟩
    have := (hGiff E).mpr (Or.inr hE)
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    exact one_ne_zero
  set sA : Mori.PrimeDivisor X' → ℝ := fun E => ∑ P ∈ Ps, |(a E P : ℝ)| with hsA
  set M : ℝ := 1 + ∑ E ∈ Exc, sA E with hM
  have hsA0 : ∀ E, 0 ≤ sA E := fun E => Finset.sum_nonneg fun P _ => abs_nonneg _
  have hMpos : 0 < M := by
    have := Finset.sum_nonneg (fun E (_ : E ∈ Exc) => hsA0 E)
    linarith
  have hsAM : ∀ E ∈ Exc, sA E < M := by
    intro E hE
    have := Finset.single_le_sum (fun E' (_ : E' ∈ Exc) => hsA0 E') hE
    linarith
  set γ : Mori.PrimeDivisor X' → ℝ := fun E => (Gp Δ - Divisor.toRDivisor KY).coeff E with hγ
  have hγlt : ∀ E ∈ Exc, γ E < 1 := fun E hE => hΓ1 E (Finset.mem_filter.mp hE).2
  obtain ⟨c₁, hc₁0, -, hc₁⟩ := exists_pos_le_finset' Exc (fun E => (1 - γ E) / M)
    (fun E hE => div_pos (by linarith [hγlt E hE]) hMpos)
  obtain ⟨c₂, hc₂0, -, hc₂⟩ := exists_pos_le_finset' (Ps.filter (· ≠ T))
    (fun P => 1 - Δ.coeff P) (fun P hP => by
      have := hΔlt P (Finset.mem_filter.mp hP).2
      linarith)
  refine ⟨min c₁ c₂, lt_min hc₁0 hc₂0, fun Δ' hsupp hT' hnear => ?_⟩
  have hδ0 : 0 < min c₁ c₂ := lt_min hc₁0 hc₂0
  have hδc : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hδc2 : min c₁ c₂ ≤ c₂ := min_le_right _ _
  generalize min c₁ c₂ = δ at hδ0 hδc hδc2 hnear
  have hout : ∀ P, P ∉ Ps → Δ'.coeff P = 0 := by
    intro P hP
    by_contra hne
    exact hP (hsupp (Finsupp.mem_support_iff.mpr hne))
  have hlt1 : ∀ P, P ≠ T → Δ'.coeff P < 1 := by
    intro P hPT
    by_cases hP : P ∈ Ps
    · have h1 := (hnear P hP hPT).2
      have h2 := hc₂ P (Finset.mem_filter.mpr ⟨hP, hPT⟩)
      have h3 := (abs_lt.mp h1).2
      linarith
    · rw [hout P hP]
      exact one_pos
  have hge0 : ∀ P, 0 ≤ Δ'.coeff P := by
    intro P
    by_cases hPT : P = T
    · rw [hPT, hT']
      exact zero_le_one
    · by_cases hP : P ∈ Ps
      · exact (hnear P hP hPT).1
      · rw [hout P hP]
  have hbd' : IsBoundary Δ' := by
    intro P
    refine ⟨hge0 P, ?_⟩
    by_cases hPT : P = T
    · rw [hPT, hT']
    · exact (hlt1 P hPT).le
  have hrd : DivisorWithCoeffs.roundDown Δ' = Finsupp.single T 1 := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPT : P = T
    · rw [hPT, hT']
      simp [DivisorWithCoeffs.coeff_apply]
    · show _ = (Finsupp.single T (1 : ℤ)) P
      rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      exact Int.floor_eq_zero_iff.mpr ⟨hge0 P, hlt1 P hPT⟩
  refine ⟨?_, hrd⟩
  have hdiff : ∀ P ∈ Ps, |Δ'.coeff P - Δ.coeff P| ≤ δ := by
    intro P hP
    by_cases hPT : P = T
    · rw [hPT, hT', hΔT]
      simpa using hδ0.le
    · exact (hnear P hP hPT).2.le
  have hΓ1' : ∀ E : Mori.PrimeDivisor X', IsExceptionalPrimeDivisor sX h E →
      (Gp Δ' - Divisor.toRDivisor KY).coeff E < 1 := by
    intro E hE
    have hEm := hExcmem E hE
    have e1 := hac E Δ' hsupp (Gp Δ') (hGp Δ')
    have e2 := hac E Δ hΔPs (Gp Δ) (hGp Δ)
    have hγE := hγlt E hEm
    have hc1 := hc₁ E hEm
    have hMδ : M * δ ≤ 1 - γ E := by
      have := (le_div_iff₀ hMpos).mp (hδc.trans hc1)
      linarith
    have hsum : ∑ P ∈ Ps, (a E P : ℝ) * Δ'.coeff P - ∑ P ∈ Ps, (a E P : ℝ) * Δ.coeff P ≤
        sA E * δ := by
      rw [← Finset.sum_sub_distrib, hsA, Finset.sum_mul]
      refine Finset.sum_le_sum fun P hP => ?_
      calc (a E P : ℝ) * Δ'.coeff P - (a E P : ℝ) * Δ.coeff P
          = (a E P : ℝ) * (Δ'.coeff P - Δ.coeff P) := by ring
        _ ≤ |(a E P : ℝ) * (Δ'.coeff P - Δ.coeff P)| := le_abs_self _
        _ = |(a E P : ℝ)| * |Δ'.coeff P - Δ.coeff P| := abs_mul _ _
        _ ≤ |(a E P : ℝ)| * δ := mul_le_mul_of_nonneg_left (hdiff P hP) (abs_nonneg _)
    have hlt : sA E * δ < M * δ := mul_lt_mul_of_pos_right (hsAM E hEm) hδ0
    have hγ' : γ E = ∑ P ∈ Ps, (a E P : ℝ) * Δ.coeff P + c E := e2
    rw [e1]
    linarith
  obtain ⟨B', hB⟩ : ∃ B' : RDivisor X, Finsupp.single T 1 + B' = Δ' :=
    ⟨Δ' - Finsupp.single T 1, add_sub_cancel _ _⟩
  have hBc : ∀ P, Δ'.coeff P = (if P = T then 1 else 0) + B'.coeff P := by
    intro P
    have := congrArg (fun D : RDivisor X => D.coeff P) hB
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply] at this ⊢
    rw [← this]
    simp [eq_comm]
  have hBS : B'.coeff T = 0 := by
    have := hBc T
    rw [hT', if_pos rfl] at this
    linarith
  have hB1 : ∀ P, B'.coeff P < 1 := by
    intro P
    by_cases hPT : P = T
    · rw [hPT, hBS]
      exact one_pos
    · have h1 := hBc P
      rw [if_neg hPT] at h1
      have := hlt1 P hPT
      linarith
  have hB0 : 0 ≤ B' := by
    intro P
    change (0 : ℝ) ≤ B'.coeff P
    by_cases hPT : P = T
    · rw [hPT, hBS]
    · have h1 := hBc P
      rw [if_neg hPT] at h1
      have := hge0 P
      linarith
  have hh' : MMP.Flips.IsLogResolution sX (Finsupp.single T 1 + B') h := by
    rw [hB]
    exact isLogResolution_of_support_subset hXn hn hbd' (hPsD₀ Δ' hsupp) hh₀
  have hKSB : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm ω) + (Finsupp.single T 1 + B')) := by
    rw [hB]
    exact hQc Δ'
  have hΓ'' : IsRCartierPullback h
      (Divisor.toRDivisor (divisorOfForm ω) + (Finsupp.single T 1 + B'))
      (Divisor.toRDivisor KY + (Gp Δ' - Divisor.toRDivisor KY)) := by
    rw [hB]
    exact hΓp Δ'
  obtain ⟨c, hc0, hc'⟩ := MMP.Flips.IsLogResolution.exists_pos_le_logDiscrepancy hK₀ hB0 hBS hB1
    hKSB hh' hKY hpush hΓ'' hΓ1'
  rw [hB] at hc'
  refine ⟨⟨hXn, hge0, ⟨n, divisorOfForm ω, hK₀, hQc Δ'⟩⟩, hbd', ?_⟩
  intro n' K' E hE b hb
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor hK₀
    (hQc Δ') hb
  exact lt_of_lt_of_le hc0 (hc' E hE b hb')

end MMP.BCHM
