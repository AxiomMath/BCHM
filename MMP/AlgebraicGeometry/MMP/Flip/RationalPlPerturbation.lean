module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlippingContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Plt.TestedOnOneResolution
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackAffine

/-!
# A rational perturbation of a pl-flipping contraction

Let `(X, Δ)` be a purely log terminal pair and `f : X ⟶ Z` a pl-flipping contraction of
`(X, Δ)`, with reduced part `S = ⌊Δ⌋` and fractional part `B = Δ - S`. Then the real boundary `B`
can be replaced by a nearby `ℚ`-divisor without losing anything: there is a `ℚ`-divisor `B'`
supported in `Supp B`, with all its coefficients in `(0, 1)`, such that `-(K_X + S + B')` is still
`f`-ample, and such that the log discrepancies of `(X, S + B')` along the divisors over `X` which
are exceptional over `X` are bounded below by a single constant `c > 0`.

## Main results

* `BCHM.IsPlFlippingContraction.exists_qDivisor_perturbation`: the rational perturbation `B'` of
  `B` and the uniform lower bound `c` on exceptional log discrepancies of `(X, S + B')`.

## Implementation notes

The base field `k` is any field of characteristic zero rather than `ℂ`; this is what the existence
of log resolutions needs.

The fractional part `B = Δ - S` is `Δ - ⌊Δ⌋`, with `⌊Δ⌋` the reduced part `Flips.reducedPart Δ`.
"Every coefficient of `B'` lies in `(0, 1)`" is asked of the prime divisors in the support of `B'`;
in particular `B'` is effective.

As in `BCHM.IsPlFlippingContraction`, `-(K_X + S + B')` is `f`-ample for some canonical divisor `K`
of `X`. As in `BCHM.IsPurelyLogTerminal`, the bound `a_ℓ(ν, X, S + B') ≥ c` quantifies over every
dimension `n`, every divisor `K` and every value the log discrepancy `Flips.IsLogDiscrepancy`
allows; the predicate only holds when `K` is a canonical divisor of `X` with `K + S + B'`
`ℝ`-Cartier, and its value does not depend on these choices.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.9
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- For a prime divisor `E` of `Y` that is not exceptional over `X`, the coefficient of the
inverse birational transform `f⁻¹_* D` along `E` is the coefficient of `D` along a fixed prime
divisor `P` of `X`. -/
private theorem exists_birationalInverseTransform_apply_eq (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X, ∀ D : RDivisor X, birationalInverseTransform f hf D E = D P := by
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

/-- A log resolution of `(X, Δ)` is a log resolution of `(X, D)` for every boundary `D` with the
same components as `Δ`. -/
private theorem isLogResolution_of_forall_coeff_ne_zero_iff [CharZero k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} (hn : topologicalKrullDim X = n) {Δ D : RDivisor X}
    {Y : Scheme.{u}} {f : Y ⟶ X} (hres : MMP.Flips.IsLogResolution sX Δ f) (hD : IsBoundary D)
    (hsupp : ∀ P, D.coeff P ≠ 0 ↔ Δ.coeff P ≠ 0) : MMP.Flips.IsLogResolution sX D f := by
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G, h01, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  refine ⟨⟨hlv.isNormalVariety, hD⟩, hYvar, hYsm, hfp, hf, G, h01, fun P => ?_, hGsnc⟩
  rw [hGiff P]
  by_cases hE : IsExceptionalPrimeDivisor sX f P
  · simp [hE]
  · obtain ⟨Q, hQ⟩ := exists_birationalInverseTransform_apply_eq hX hn f hY hf hE
    simp only [hE, or_false, DivisorWithCoeffs.coeff_apply, hQ]
    exact (hsupp Q).symm

/-- **Crepant coefficients of a plt pair along exceptional divisors are smaller than one.** -/
private theorem coeff_lt_one_of_isExceptionalPrimeDivisor [PerfectField k] [CompactSpace X]
    {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Δ))
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsProper f] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {E : Mori.PrimeDivisor Y} (hE : IsExceptionalPrimeDivisor sX f E) : Γ.coeff E < 1 := by
  have hX := hΔ.toIsLogPair.isNormalVariety
  obtain ⟨hKY, -⟩ :=
    isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback hX hω0 hK f hY hf
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω0
  have hKDY : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let ER : ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
    change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY E
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hω0 hK hKΔ f hY hf hΓ hKY ER _).mpr h1
  have h3 : IsLogDiscrepancy sX n (divisorOfForm ω) Δ
      (ER.valuation.comap (functionFieldMap f)) (1 + -Γ.coeff E) := ⟨_, h2, rfl⟩
  obtain ⟨hY', hf', hp, hexc⟩ := hE
  let D : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨Y, f, hY', hf', E⟩ hp
  have hDv : D.valuation = ER.valuation.comap (functionFieldMap f) := by
    rw [hER]
    rfl
  have h4 := hΔ.logDiscrepancy_pos n _ D hexc _ (by rw [hDv]; exact h3)
  linarith

end Aux

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private lemma isCartierCombination_single_of_isQFactorial {k : Type u} [Field k]
    {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX) (P : Mori.PrimeDivisor X) (c : ℝ) :
    IsCartierCombination (Finsupp.single P c : RDivisor X) := by
  obtain ⟨m, hm, hC⟩ := hX.2 (Finsupp.single P 1)
  refine ⟨1, fun _ => c / m, fun _ => (m : ℤ) • Finsupp.single P 1, fun _ => hC, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext Q
  by_cases hQ : Q = P
  · subst hQ
    simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply]
    field_simp
  · simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
      Ne.symm hQ]

/-- On a `ℚ`-factorial variety every `ℝ`-divisor is an `ℝ`-combination of Cartier divisors. -/
private theorem isCartierCombination_of_isQFactorial {k : Type u} [Field k]
    {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX) (D : RDivisor X) :
    IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => by simpa using ha.smul_add_smul hb 1 1)
    MMP.Flips.IsCartierCombination.zero
    (fun P _ => isCartierCombination_single_of_isQFactorial hX P _)

end Cartier

/-- **A rational perturbation of a pl-flipping contraction.** Let `f : X ⟶ Z` be a pl-flipping
contraction of the plt pair `(X, Δ)`, over a field of characteristic zero, and let `S = ⌊Δ⌋` and
`B = Δ - S`. Then there is a `ℚ`-divisor `B'` with `Supp B' ⊆ Supp B` and all coefficients in
`(0, 1)` such that `-(K_X + S + B')` is `f`-ample, and there is `c > 0` with
`a_ℓ(ν, X, S + B') ≥ c` for every divisor `ν` over `X` exceptional over `X`. -/
@[mmp "lem_bqp_rational_pl_perturbation"]
public theorem IsPlFlippingContraction.exists_qDivisor_perturbation {k : Type u} [Field k]
    [CharZero k] {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Δ : RDivisor X} {f : X ⟶ Z} (hf : IsPlFlippingContraction sX sZ Δ f) :
    ∃ B' : QDivisor X,
      B'.support ⊆ (Δ - Divisor.toRDivisor (reducedPart Δ)).support ∧
      (∀ P ∈ B'.support, B'.coeff P ∈ Set.Ioo 0 1) ∧
      (∃ (n : ℕ) (K : Divisor X), K.IsCanonicalDivisor sX n ∧
        IsRelativelyAntiAmple f
          (Divisor.toRDivisor K + (Divisor.toRDivisor (reducedPart Δ) + QDivisor.toRDivisor B'))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (K : Divisor X) (E : ProperDivisorOver k sX), E.IsExceptional →
        ∀ b : ℝ, IsLogDiscrepancy sX n K
          (Divisor.toRDivisor (reducedPart Δ) + QDivisor.toRDivisor B') E.valuation b → c ≤ b := by
  classical
  have hpl := hf.isPurelyLogTerminal
  have hX : IsNormalVariety k sX := hpl.toIsLogPair.isNormalVariety
  have hbd : IsBoundary Δ := hpl.isBoundary
  have hfQ := hf.isQFactorial
  obtain ⟨n, K, hK, hamp⟩ := hf.exists_isRelativelyAntiAmple
  obtain ⟨S, hS⟩ := hf.exists_reducedPart_eq_single
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : divisorOfForm ω = K := Finsupp.ext fun P => hωK P
  subst hKω
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hredR : Divisor.toRDivisor (reducedPart Δ) = (Finsupp.single S (1 : ℝ) : RDivisor X) := by
    rw [hS]
    refine Finsupp.ext fun Q => ?_
    have h1 := Divisor.coeff_toRDivisor (Finsupp.single S (1 : ℤ) : Divisor X) Q
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
    rw [h1]
    by_cases hQ : S = Q
    · subst hQ
      simp
    · simp [Finsupp.single_apply, hQ]
  have hfloor : ∀ Q, (⌊Δ.coeff Q⌋ : ℤ) = if S = Q then 1 else 0 := by
    intro Q
    have h1 := DivisorWithCoeffs.coeff_roundDown Δ Q
    have h2 : (reducedPart Δ).coeff Q = (Finsupp.single S (1 : ℤ) : Divisor X) Q := by
      rw [hS]
      rfl
    rw [← h1, h2, Finsupp.single_apply]
  have hΔS : Δ.coeff S = 1 := by
    have h1 := hfloor S
    rw [if_pos rfl] at h1
    have h2 := (Int.floor_eq_iff.mp h1).1
    have h3 := (hbd S).2
    push_cast at h2
    linarith
  have hΔlt : ∀ Q, Q ≠ S → Δ.coeff Q < 1 := by
    intro Q hQ
    have h1 := hfloor Q
    rw [if_neg (Ne.symm hQ)] at h1
    have h2 := (Int.floor_eq_iff.mp h1).2
    push_cast at h2
    linarith
  set B : RDivisor X := Δ - Divisor.toRDivisor (reducedPart Δ) with hBdef
  have hBc : ∀ Q, B.coeff Q = if Q = S then 0 else Δ.coeff Q := by
    intro Q
    rw [hBdef, hredR]
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hQ : Q = S
    · subst hQ
      have := hΔS
      rw [DivisorWithCoeffs.coeff_apply] at this
      simp [this]
    · simp [hQ, Ne.symm hQ]
  have hΔdec : Δ = (Finsupp.single S (1 : ℝ) : RDivisor X) + B := by
    rw [hBdef, hredR]
    abel
  obtain ⟨ι, _, P, b, hP, hbB, hPS, hb0, hb1⟩ : ∃ (ι : Type u) (_ : Fintype ι)
      (P : ι → Mori.PrimeDivisor X) (b : ι → ℝ), Function.Injective P ∧
      ∑ i, (Finsupp.single (P i) (b i) : RDivisor X) = B ∧ (∀ i, P i ≠ S) ∧
      (∀ i, 0 < b i) ∧ ∀ i, b i < 1 := by
    have hPS : ∀ i : B.support, i.1 ≠ S := by
      intro i h
      have h1 := hBc i.1
      have h2 : B.coeff i.1 ≠ 0 := by
        have := i.2
        rwa [Finsupp.mem_support_iff] at this
      rw [if_pos h] at h1
      exact h2 h1
    have hbΔ : ∀ i : B.support, B.coeff i.1 = Δ.coeff i.1 := by
      intro i
      rw [hBc, if_neg (hPS i)]
    refine ⟨B.support, inferInstance, Subtype.val, fun i => B.coeff i.1, Subtype.val_injective,
      ?_, hPS, fun i => ?_, fun i => ?_⟩
    · rw [Finset.sum_coe_sort B.support (fun x => Finsupp.single x (B.coeff x))]
      exact Finsupp.sum_single B
    · have h1 : B.coeff i.1 ≠ 0 := by
        have := i.2
        rwa [Finsupp.mem_support_iff] at this
      show 0 < B.coeff i.1
      rw [hbΔ] at h1 ⊢
      exact lt_of_le_of_ne (hbd _).1 (Ne.symm h1)
    · show B.coeff i.1 < 1
      rw [hbΔ]
      exact hΔlt _ (hPS i)
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → RDivisor X, ∀ c, D c =
      (Finsupp.single S (1 : ℝ) : RDivisor X) + ∑ i, Finsupp.single (P i) (c i) :=
    ⟨_, fun _ => rfl⟩
  have hΔD : Δ = D b := by rw [hD, hbB, ← hΔdec]
  have hDcases : ∀ (c : ι → ℝ) (Q : Mori.PrimeDivisor X),
      (Q = S ∧ (D c).coeff Q = 1) ∨ (∃ i, Q = P i ∧ (D c).coeff Q = c i) ∨
        (Q ≠ S ∧ (∀ i, Q ≠ P i) ∧ (D c).coeff Q = 0) := by
    intro c Q
    by_cases hQS : Q = S
    · left
      refine ⟨hQS, ?_⟩
      subst hQS
      rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.add_apply,
        Finsupp.univ_sum_single_apply_of_forall_ne c hPS]
      simp
    · by_cases hQi : ∃ i, P i = Q
      · right; left
        obtain ⟨i, rfl⟩ := hQi
        refine ⟨i, rfl, ?_⟩
        rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.add_apply,
          Finsupp.univ_sum_single_apply_of_injective hP c i, Finsupp.single_apply,
          if_neg (hPS i).symm]
        simp
      · right; right
        push Not at hQi
        refine ⟨hQS, fun i => (hQi i).symm, ?_⟩
        rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.add_apply,
          Finsupp.univ_sum_single_apply_of_forall_ne c hQi, Finsupp.single_apply,
          if_neg (Ne.symm hQS)]
        simp
  have hDfacts : ∀ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < 1) →
      IsBoundary (D c) ∧ (∀ Q, (D c).coeff Q ≠ 0 ↔ Δ.coeff Q ≠ 0) ∧
        (∀ Q, (D c).coeff Q ≤ 1) := by
    intro c hc
    have hb : ∀ i, 0 < b i ∧ b i < 1 := fun i => ⟨hb0 i, hb1 i⟩
    refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_⟩
    · rcases hDcases c Q with ⟨-, h⟩ | ⟨i, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(hc i).1.le, (hc i).2.le⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [hΔD]
      rcases hDcases c Q with ⟨hQ, h⟩ | ⟨i, hQ, h⟩ | ⟨hQ, hQ', h⟩
      · rcases hDcases b Q with ⟨-, h'⟩ | ⟨i', hi', h'⟩ | ⟨hQ2, -, h'⟩
        · rw [h, h']
        · exact absurd (hi'.symm.trans hQ) (hPS i')
        · exact absurd hQ hQ2
      · rcases hDcases b Q with ⟨hQS, -⟩ | ⟨i', hi', h'⟩ | ⟨-, hQ2, -⟩
        · exact absurd (hQ.symm.trans hQS) (hPS i)
        · have : i = i' := hP (hQ.symm.trans hi')
          subst this
          rw [h, h']
          exact iff_of_true (hc i).1.ne' (hb0 i).ne'
        · exact absurd hQ (hQ2 i)
      · rcases hDcases b Q with ⟨hQS, -⟩ | ⟨i', hi', -⟩ | ⟨-, -, h'⟩
        · exact absurd hQS hQ
        · exact absurd hi' (hQ' i')
        · rw [h, h']
    · rcases hDcases c Q with ⟨-, h⟩ | ⟨i, -, h⟩ | ⟨-, -, h⟩
      · exact h.le
      · rw [h]; exact (hc i).2.le
      · rw [h]; exact zero_le_one
  haveI : IsProper f := hf.isSmall.isProper
  obtain ⟨δ, hδ, hamp'⟩ := exists_pos_isRelativelyAmple_add_sum_smul k sX sZ hX
    hf.isNormalVariety_target f hf.isSmall.comp_eq
    (A := -(Divisor.toRDivisor (divisorOfForm ω) + Δ)) hamp
    (fun i : ι => (Finsupp.single (P i) (1 : ℝ) : RDivisor X))
    (fun i => isCartierCombination_single_of_isQFactorial hfQ _ _)
  obtain ⟨Y, φ, hres, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX Δ hbd
  obtain ⟨hlv, hYvar, hYsm, hfp, hfb, -⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (φ ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant φ := hfb.isDominant
  have hY : IsNormalVariety k (φ ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback hX hω0 hK φ hY hfb
  obtain ⟨G₀, hG₀, -⟩ := existsUnique_isRCartierPullback φ
    (isCartierCombination_of_isQFactorial hfQ
      (Divisor.toRDivisor (divisorOfForm ω) + (Finsupp.single S (1 : ℝ) : RDivisor X)))
  choose g hg using fun i : ι => (existsUnique_isRCartierPullback φ
    (isCartierCombination_single_of_isQFactorial hfQ (P i) (1 : ℝ))).exists
  have hpb : ∀ x : ι → ℝ, IsRCartierPullback φ (Divisor.toRDivisor (divisorOfForm ω) + D x)
      (G₀ + ∑ i, x i • g i) := by
    intro x
    convert hG₀.add_sum_smul hg x using 1
    rw [hD, ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  obtain ⟨Ex, a, Gd, hEx, -⟩ := discrepancy_formula hX Δ ω hω0 hK
    (isCartierCombination_of_isQFactorial hfQ _) φ hY hfb
  set K' := divisorOfForm (pullbackRationalPluriForms sX φ ω) with hK'
  let A : Mori.PrimeDivisor Y → (ι → ℝ) → ℝ := fun E x =>
    G₀.coeff E + ∑ i, x i * (g i).coeff E - ((K'.coeff E : ℤ) : ℝ)
  have hΓc : ∀ (x : ι → ℝ) E,
      ((G₀ + ∑ i, x i • g i) - Divisor.toRDivisor K').coeff E = A E x := by
    intro x E
    simp only [A, DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hAb : ∀ E ∈ Ex, A E b < 1 := by
    intro E hE
    have hΓb : IsRCartierPullback φ (Divisor.toRDivisor (divisorOfForm ω) + Δ)
        (Divisor.toRDivisor K' + ((G₀ + ∑ i, b i • g i) - Divisor.toRDivisor K')) := by
      rw [add_sub_cancel, hΔD]
      exact hpb b
    have := coeff_lt_one_of_isExceptionalPrimeDivisor hpl hω0 hK
      (isCartierCombination_of_isQFactorial hfQ _) φ hY hfb hΓb ((hEx E).1 hE)
    rwa [hΓc] at this
  have hev : ∀ᶠ x in nhds b, (∀ i, |b i - x i| < δ) ∧ (∀ i, 0 < x i ∧ x i < 1) ∧
      ∀ E ∈ Ex, A E x < 1 := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_)
      (Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_)
        ((Filter.eventually_all_finset Ex).2 fun E hE => ?_))
    · have : Continuous fun x : ι → ℝ => |b i - x i| := by fun_prop
      exact (this.tendsto b).eventually (gt_mem_nhds (by simpa using hδ))
    · exact (((continuous_apply i).tendsto b).eventually (lt_mem_nhds (hb0 i))).and
        (((continuous_apply i).tendsto b).eventually (gt_mem_nhds (hb1 i)))
    · have : Continuous (A E) := by
        simp only [A]
        fun_prop
      exact (this.tendsto b).eventually (gt_mem_nhds (hAb E hE))
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).exists_of_eventually_nhds hev
  have hq1' : ∀ i, |b i - (q i : ℝ)| < δ := hq1
  have hq2' : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 := hq2
  have hq3' : ∀ E ∈ Ex, A E (fun i => (q i : ℝ)) < 1 := hq3
  have hB'R : QDivisor.toRDivisor (∑ i, Finsupp.single (P i) (q i) : QDivisor X) =
      ∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ) := by
    simp only [map_sum, QDivisor.toRDivisor_single]
  have hPmem : ∀ i, P i ∈ B.support := fun i => by
    rw [Finsupp.mem_support_iff, ← hbB, Finsupp.univ_sum_single_apply_of_injective hP b i]
    exact (hb0 i).ne'
  refine ⟨∑ i, Finsupp.single (P i) (q i), ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    by_contra hQ'
    rw [Finsupp.mem_support_iff] at hQ
    exact hQ (Finsupp.univ_sum_single_apply_of_forall_ne q fun i hi => hQ' (hi ▸ hPmem i))
  · intro Q hQ
    rw [Finsupp.mem_support_iff] at hQ
    by_cases hQi : ∃ i, P i = Q
    · obtain ⟨i, rfl⟩ := hQi
      have hc : (∑ i, Finsupp.single (P i) (q i) : QDivisor X).coeff (P i) = q i := by
        rw [DivisorWithCoeffs.coeff_apply]
        exact Finsupp.univ_sum_single_apply_of_injective hP q i
      rw [hc]
      exact ⟨by exact_mod_cast (hq2' i).1, by exact_mod_cast (hq2' i).2⟩
    · push Not at hQi
      exact absurd (Finsupp.univ_sum_single_apply_of_forall_ne q hQi) hQ
  · refine ⟨n, divisorOfForm ω, hK, ?_⟩
    show IsRelativelyAmple f _
    have e : -(Divisor.toRDivisor (divisorOfForm ω) +
        (Divisor.toRDivisor (reducedPart Δ) +
          QDivisor.toRDivisor (∑ i, Finsupp.single (P i) (q i) : QDivisor X))) =
        -(Divisor.toRDivisor (divisorOfForm ω) + Δ) +
          ∑ i, (b i - (q i : ℝ)) • (Finsupp.single (P i) (1 : ℝ) : RDivisor X) := by
      have h1 : ∑ i, (b i - (q i : ℝ)) • (Finsupp.single (P i) (1 : ℝ) : RDivisor X) =
          ∑ i, Finsupp.single (P i) (b i) - ∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_sub]
      rw [h1, hredR, hB'R, hbB, hΔdec]
      abel
    rw [e]
    exact hamp' (fun i => b i - (q i : ℝ)) hq1'
  · have hx01 : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 := hq2'
    obtain ⟨hbdx, hsuppx, -⟩ := hDfacts (fun i => (q i : ℝ)) hx01
    have hlr : MMP.Flips.IsLogResolution sX (D fun i => (q i : ℝ)) φ :=
      isLogResolution_of_forall_coeff_ne_zero_iff hX hn hres hbdx hsuppx
    rw [hD] at hlr
    have hB : 0 ≤ (∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ) : RDivisor X) :=
      Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 (hx01 i).1.le
    have hBS : (∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ) : RDivisor X).coeff S = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.univ_sum_single_apply_of_forall_ne _ hPS
    have hB1 : ∀ Q, (∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ) : RDivisor X).coeff Q < 1 := by
      intro Q
      rw [DivisorWithCoeffs.coeff_apply]
      by_cases hQi : ∃ i, P i = Q
      · obtain ⟨i, rfl⟩ := hQi
        rw [Finsupp.univ_sum_single_apply_of_injective hP]
        exact (hx01 i).2
      · push Not at hQi
        rw [Finsupp.univ_sum_single_apply_of_forall_ne _ hQi]
        exact one_pos
    have hKSB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) +
        ((Finsupp.single S (1 : ℝ) : RDivisor X) +
          ∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ))) :=
      isCartierCombination_of_isQFactorial hfQ _
    have hΓ : IsRCartierPullback φ (Divisor.toRDivisor (divisorOfForm ω) +
        ((Finsupp.single S (1 : ℝ) : RDivisor X) +
          ∑ i, Finsupp.single (P i) ((q i : ℚ) : ℝ)))
        (Divisor.toRDivisor K' +
          ((G₀ + ∑ i, (fun i => (q i : ℝ)) i • g i) - Divisor.toRDivisor K')) := by
      rw [add_sub_cancel]
      have := hpb fun i => (q i : ℝ)
      rwa [hD] at this
    have hΓ1 : ∀ E : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sX φ E →
        ((G₀ + ∑ i, (fun i => (q i : ℝ)) i • g i) - Divisor.toRDivisor K').coeff E < 1 := by
      intro E hE
      rw [hΓc]
      exact hq3' E ((hEx E).2 hE)
    obtain ⟨c, hc0, hc⟩ := MMP.Flips.IsLogResolution.exists_pos_le_logDiscrepancy hK hB hBS hB1
      hKSB hlr hKY hpush hΓ hΓ1
    refine ⟨c, hc0, fun n' K'' E hE bb hbb => ?_⟩
    rw [hredR, hB'R] at hbb
    exact hc E hE bb (hbb.of_isCanonicalDivisor hK hKSB)

end MMP.BCHM
