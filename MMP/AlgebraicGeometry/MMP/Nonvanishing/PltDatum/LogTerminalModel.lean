module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralSncMember
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberExists
public import MMP.AlgebraicGeometry.Singularities.LogSmoothKlt
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt
public import MMP.AlgebraicGeometry.Singularities.LogSmoothLc
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.BigEffectiveRepresentative
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Divisor.Negativity.NefPerturbation
public import MMP.AlgebraicGeometry.Singularities.PltNegativeContractionImage
public import MMP.AlgebraicGeometry.Singularities.PltDlt
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardRelativeLinearEquivalence
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
# Log terminal models of big plt adjoint divisors

Assume the existence of log terminal models in dimension $n$
(`BCHM.ExistenceOfLogTerminalModels`). Let $X$ be a smooth projective complex variety of dimension
$n$ and $(X, Δ)$ a log smooth log pair with $Δ = S + A + B$ a boundary, where $S$ is a prime
divisor, $⌊Δ⌋ = S$, $A ≥ 0$ is an ample $ℚ$-divisor and $B ≥ 0$, such that $K_X + Δ$ is big. Then
$K_X + Δ$ has a log terminal model over $\operatorname{Spec} ℂ$.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isLogSmooth`: a big log smooth
  plt adjoint divisor $K_X + S + A + B$ with $A$ ample has a log terminal model.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}` with structure morphisms to
$\operatorname{Spec} ℂ$. The canonical divisor $K_X$ is a divisor satisfying
`Mori.Divisor.IsCanonicalDivisor` in dimension $n$, which includes the condition that $X$ has
dimension $n$; smoothness of $X$ is part of the log smoothness `BCHM.IsLogSmooth`. The prime
divisor $S$ enters $Δ$ with coefficient $1$ through `Finsupp.single`, and $⌊Δ⌋ = S$ is stated with
`Mori.DivisorWithCoeffs.roundDown`. Ampleness of the $ℚ$-divisor $A$ is `Flips.IsRelativelyAmple`
of its image as an $ℝ$-divisor, and bigness of $K_X + Δ$ is `Mori.RDivisor.IsBigOver` along the
structure morphism of $X$.

A log terminal model over $\operatorname{Spec} ℂ$ is `BCHM.RationalMap.IsLogTerminalModel` in
which the morphisms to the base are the structure morphisms of the source and the target.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- Adding a real combination of principal divisors preserves relative nefness. -/
private theorem isRelativelyNef_add_sum_principal {W V : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [QuasiCompact sW] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] {p : W ⟶ V} {M : RDivisor W} (hM : IsRelativelyNef ℂ sW p M) {m : ℕ}
    (c : Fin m → ℝ) (ψ : Fin m → (RationalFunctions W)ˣ) :
    IsRelativelyNef ℂ sW p (M + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  have hcart : ∀ i, (principalDivisor (ψ i)).IsCartier := fun i =>
    Divisor.isCartier_principalDivisor (ψ i)
  have hNc : IsCartierCombination (∑ i, (-c i) • Divisor.toRDivisor (principalDivisor (ψ i))) :=
    ⟨m, fun i => -c i, fun i => principalDivisor (ψ i), hcart, by
      simp_rw [← toRDivisor_eq_mapCoeffs]⟩
  have key := isRelativelyNef_sub_of_eq_zero hM hNc (fun C _ m' r L x hx => by
    have h1 := isRIntersectionNumber_sum_degreeOn ℂ sW C (fun i => -c i)
      (fun i => principalDivisor (ψ i)) hcart
    rw [(IsRIntersectionNumber.eq_and_linear ℂ sW C).1 _ _ _ _ _ _ _ hx h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sW C.ι C.dim_le (hcart i)
      (Divisor.linearlyEquivalent_principalDivisor_zero (ψ i))
    simp [this])
  convert key using 1
  simp [neg_smul, Finset.sum_neg_distrib]

/-- Relative nefness is invariant under `ℝ`-linear equivalence. -/
private theorem isRelativelyNef_of_rLinearlyEquivalent {W V : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [QuasiCompact sW] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] {p : W ⟶ V} {M M' : RDivisor W} (hM : IsRelativelyNef ℂ sW p M)
    (h : M'.RLinearlyEquivalent M) : IsRelativelyNef ℂ sW p M' := by
  obtain ⟨m, c, ψ, hc⟩ := h
  have e : M' = M + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
    rw [← hc]; abel
  rw [e]
  exact isRelativelyNef_add_sum_principal hM c ψ

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold Intersection.reducedDivisor
  rw [Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

end Aux

/-- **Log terminal models of big plt adjoint divisors.** Assume `ExistenceOfLogTerminalModels n`.
Let `X` be a smooth projective complex variety with canonical divisor `K` of dimension `n`, and
`(X, Δ)` a log smooth log pair with `Δ = S + A + B` a boundary, where `S` is a prime divisor with
`⌊Δ⌋ = S`, `A ≥ 0` is an ample `ℚ`-divisor and `B ≥ 0`, such that `K + Δ` is big. Then `K + Δ` has
a log terminal model `φ : X ⤏ Y` over `Spec ℂ`. -/
@[mmp "lem_bnv_plt_ltm"]
public theorem ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isLogSmooth {n : ℕ}
    (hC : ExistenceOfLogTerminalModels n)
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Δ : RDivisor X} (S : Mori.PrimeDivisor X) (A : QDivisor X) (B : RDivisor X)
    (hΔSAB : Δ = Finsupp.single S 1 + A.toRDivisor + B)
    (hΔ : IsLogSmooth sX Δ) (hΔb : IsBoundary Δ)
    (hrd : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hA₀ : 0 ≤ A) (hA : IsRelativelyAmple sX A.toRDivisor) (hB : 0 ≤ B)
    (hbig : (Divisor.toRDivisor K + Δ).IsBigOver sX) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (φ : X.RationalMap Y), RationalMap.IsLogTerminalModel sX sY sX sY n K Δ φ := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ.isLogPair.isNormalVariety
  have hGP : IsGrothendieckProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).mp hX
  haveI : IsProper sX := hGP.isProper
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  have hcart : ∀ D : Divisor X, D.IsCartier := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => exact Divisor.isCartier_zero
    | add f g hf hg => exact hf.add hg
    | single E m =>
      have := (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hΔ.isSmoothScheme E).zsmul m
      simpa [Finsupp.smul_single] using this
  have hCC : ∀ D : RDivisor X, IsCartierCombination D :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  have hU : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
    rw [Mori.isProjectiveVariety_iff]
    refine ⟨{ }, ?_⟩
    exact isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of ℂ)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of ℂ)))
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine (𝟙 (Spec (.of ℂ))))
  have hUn : IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := ⟨hU.toIsVariety, inferInstance⟩
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨hU.toIsVariety, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
  haveI : Uncountable ℂ := Function.Injective.uncountable Complex.ofReal_injective
  have hAR : ∀ P, A.toRDivisor P = (A P : ℝ) := fun P => by
    have := QDivisor.coeff_toRDivisor A P
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hA0 : ∀ P, 0 ≤ A P := fun P => by simpa using hA₀ P
  have hB0 : ∀ P, 0 ≤ B P := fun P => by simpa using hB P
  have hΔP : ∀ P, Δ P = (if S = P then (1 : ℝ) else 0) + (A P : ℝ) + B P := by
    intro P
    rw [hΔSAB]
    simp [Finsupp.single_apply, hAR]
  have hΔb' : ∀ P, 0 ≤ Δ P ∧ Δ P ≤ 1 := fun P => by
    have := hΔb P
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hfl : ∀ P, ⌊Δ P⌋ = (if S = P then (1 : ℤ) else 0) := fun P => by
    have h := congrArg (fun D : Divisor X => D.coeff P) hrd
    have h2 := DivisorWithCoeffs.coeff_roundDown Δ P
    simp only [DivisorWithCoeffs.coeff_apply] at h h2
    rw [← h2, h]
    simp [Finsupp.single_apply]
  have hSΔ : Δ S = 1 := by
    have h1 := hfl S
    rw [if_pos rfl] at h1
    have h2 := Int.floor_eq_iff.1 h1
    have := (hΔb' S).2
    push_cast at h2
    linarith [h2.1]
  have hltΔ : ∀ P, P ≠ S → Δ P < 1 := fun P hP => by
    have h1 := hfl P
    rw [if_neg (Ne.symm hP)] at h1
    have h2 := Int.floor_eq_iff.1 h1
    push_cast at h2
    linarith [h2.2]
  have hBS : B S = 0 := by
    have := hΔP S
    simp at this
    have : (0:ℝ) ≤ (A S : ℝ) := by exact_mod_cast hA0 S
    have : (0:ℝ) ≤ B S := hB0 S
    linarith
  obtain ⟨δ, hδ, hampδ⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
    (𝟙 (Spec (.of ℂ))) hXn hUn sX (Category.comp_id sX) hA
    (fun _ : Unit => (Finsupp.single S (1 : ℝ) : RDivisor X)) (fun _ => hCC _)
  obtain ⟨ε, hε0, hε1⟩ := exists_rat_btwn (lt_min hδ one_pos)
  have hεδ : (ε : ℝ) < δ := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hε1' : (ε : ℝ) < 1 := lt_of_lt_of_le hε1 (min_le_right _ _)
  have hε0' : (0 : ℝ) < ε := hε0
  set A₀ : QDivisor X := A + (ε : ℚ) • (Finsupp.single S (1 : ℚ) : QDivisor X) with hA₀def
  have hA₀R : A₀.toRDivisor =
      A.toRDivisor + (ε : ℝ) • (Finsupp.single S (1 : ℝ) : RDivisor X) := by
    refine Finsupp.ext fun P => ?_
    have h1 := QDivisor.coeff_toRDivisor A₀ P
    simp only [DivisorWithCoeffs.coeff_apply] at h1
    have h2 : (A + (ε : ℚ) • (Finsupp.single S (1 : ℚ) : QDivisor X)) P =
        A P + ε * (if S = P then 1 else 0) := by
      simp [Finsupp.single_apply]
    rw [h1, hA₀def, h2, Finsupp.add_apply, hAR, Finsupp.smul_apply]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp
  have hA₀amp : IsRelativelyAmple sX A₀.toRDivisor := by
    have := hampδ (fun _ => (ε : ℝ)) (fun _ => by
      rw [abs_of_pos hε0']; exact hεδ)
    rw [hA₀R]
    simpa using this
  set E : RDivisor X := Finsupp.single S 1 + B with hEdef
  set Sg : Divisor X := Intersection.reducedDivisor E with hSgdef
  have hEP : ∀ P, E P = (if S = P then (1 : ℝ) else 0) + B P := fun P => by
    simp [hEdef, Finsupp.single_apply]
  have hSgc : ∀ P, Sg.coeff P = if E P ≠ 0 then 1 else 0 := fun P =>
    coeff_reducedDivisor_eq E P
  have hSgred : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1 := fun P => by
    rw [hSgc]; split_ifs <;> simp
  have hSgsupp : ∀ P, P ∈ Sg.support ↔ E P ≠ 0 := fun P => by
    rw [Finsupp.mem_support_iff]
    have := hSgc P
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    split_ifs with h <;> simp [h]
  have hSgsnc : IsSNCDivisor sX Sg := by
    refine MMP.Flips.IsSNCDivisor.of_support_subset' hΔ.isSNCDivisor hSgred ?_
    intro P hP
    rw [hSgsupp] at hP
    have hΔne : Δ P ≠ 0 := by
      rw [hEP] at hP
      by_cases hSP : S = P
      · rw [← hSP, hSΔ]; exact one_ne_zero
      · have hBP : B P ≠ 0 := by simpa [hSP] using hP
        have h1 : 0 < B P := lt_of_le_of_ne (hB0 P) (Ne.symm hBP)
        have h2 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA0 P
        rw [hΔP, if_neg hSP]
        exact ne_of_gt (by linarith)
    have := coeff_reducedDivisor_eq Δ P
    rw [Finsupp.mem_support_iff]
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this, if_pos hΔne]
    exact one_ne_zero
  have hvg := containsVeryGeneralMember_isSNCDivisor_add sX hX hΔ.isSmoothScheme (S := Sg)
    (Or.inr hSgsnc) A₀
  obtain ⟨Aε, hAεmem, m, A', H, hm, hA'0, hA'c, hHq, hlinA, hAεeq, hAεamp, hAεlin⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hX hA₀amp hvg
  obtain ⟨m', hm', A'', hAε2, hred, hdisj, hsnc⟩ := hAεmem
  have hm'pos : (2 : ℝ) ≤ m' := by exact_mod_cast hm'
  have hAεP : ∀ P, Aε.toRDivisor P = ((m' : ℝ))⁻¹ * (A'' P : ℝ) := fun P => by
    have h1 := QDivisor.coeff_toRDivisor Aε P
    simp only [DivisorWithCoeffs.coeff_apply] at h1
    have h3 := Divisor.coeff_toQDivisor A'' P
    simp only [DivisorWithCoeffs.coeff_apply] at h3
    rw [h1, hAε2, Finsupp.smul_apply, h3]
    push_cast
    simp
  have hA''red : ∀ P, A'' P = 0 ∨ A'' P = 1 := fun P => by
    simpa [DivisorWithCoeffs.coeff_apply] using hred P
  have hA''E : ∀ P, A'' P ≠ 0 → S ≠ P ∧ B P = 0 := fun P hP => by
    have h := Finset.disjoint_left.1 hdisj (Finsupp.mem_support_iff.2 hP)
    rw [hSgsupp, not_not, hEP] at h
    by_cases hSP : S = P
    · rw [if_pos hSP] at h
      have := hB0 P
      linarith
    · rw [if_neg hSP] at h
      exact ⟨hSP, by linarith⟩
  set Θ : RDivisor X :=
    (1 - (ε : ℝ)) • (Finsupp.single S (1 : ℝ) : RDivisor X) + Aε.toRDivisor + B with hΘdef
  have hΘP : ∀ P, Θ P =
      (1 - (ε : ℝ)) * (if S = P then 1 else 0) + ((m' : ℝ))⁻¹ * (A'' P : ℝ) + B P := fun P => by
    rw [hΘdef, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, hAεP]
    simp [Finsupp.single_apply]
  have hm'0 : (0 : ℝ) < ((m' : ℝ))⁻¹ := by
    have : (0 : ℝ) < m' := by linarith
    positivity
  have hm'1 : ((m' : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one₀ (by linarith)]
    linarith
  have hΘ01 : ∀ P, 0 ≤ Θ P ∧ Θ P < 1 := fun P => by
    rw [hΘP]
    rcases hA''red P with h0 | h1
    · rw [h0]
      by_cases hSP : S = P
      · have hB' : B P = 0 := by rw [← hSP]; exact hBS
        rw [if_pos hSP, hB']
        simp only [Int.cast_zero, mul_zero, add_zero, mul_one]
        constructor <;> linarith
      · rw [if_neg hSP]
        have h1 := hltΔ P (Ne.symm hSP)
        have h2 := hΔP P
        rw [if_neg hSP] at h2
        have h3 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA0 P
        simp only [Int.cast_zero, mul_zero, zero_add, mul_zero]
        exact ⟨hB0 P, by linarith⟩
    · obtain ⟨hSP, hBP⟩ := hA''E P (by rw [h1]; exact one_ne_zero)
      rw [if_neg hSP, hBP, h1]
      simp only [Int.cast_one, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨hm'0.le, hm'1⟩
  have hredΘ : Intersection.reducedDivisor Θ = A'' + Sg := by
    refine Finsupp.ext fun P => ?_
    have h1 := coeff_reducedDivisor_eq Θ P
    have h2 := hSgc P
    simp only [DivisorWithCoeffs.coeff_apply] at h1 h2
    have h3 : (A'' + Sg) P = A'' P + Sg P := Finsupp.add_apply _ _ _
    rw [h1, h3, h2, hΘP, hEP]
    rcases hA''red P with h0 | h1
    · rw [h0]
      by_cases hSP : S = P
      · have hB' := hB0 P
        rw [if_pos hSP]
        have h3 : (1 - (ε : ℝ)) * 1 + ((m' : ℝ))⁻¹ * ((0 : ℤ) : ℝ) + B P ≠ 0 := by
          simp only [Int.cast_zero, mul_zero, add_zero, mul_one]
          linarith
        have h4 : (1 : ℝ) + B P ≠ 0 := by linarith
        rw [if_pos h3, if_pos h4]
        simp
      · rw [if_neg hSP]
        simp
    · obtain ⟨hSP, hBP⟩ := hA''E P (by rw [h1]; exact one_ne_zero)
      rw [h1, hBP, if_neg hSP]
      have h3 : (1 - (ε : ℝ)) * 0 + ((m' : ℝ))⁻¹ * ((1 : ℤ) : ℝ) + 0 ≠ 0 := by
        simp only [Int.cast_one, mul_one, mul_zero, zero_add, add_zero]
        exact ne_of_gt hm'0
      rw [if_pos h3]
      simp
  have hΘls : IsLogSmooth sX Θ := by
    refine ⟨⟨hXn, ?_, ⟨n, K, hK, hCC _⟩⟩, hΔ.isSmoothScheme, ?_⟩
    · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 (fun P => by simpa using (hΘ01 P).1)
    · rw [hredΘ]; exact hsnc
  have hΘrd : DivisorWithCoeffs.roundDown Θ = 0 := by
    refine Finsupp.ext fun P => ?_
    have h := DivisorWithCoeffs.coeff_roundDown Θ P
    have h0 : (0 : DivisorWithCoeffs ℤ X).coeff P = 0 := rfl
    change (DivisorWithCoeffs.roundDown Θ).coeff P = (0 : DivisorWithCoeffs ℤ X).coeff P
    rw [h, h0, Int.floor_eq_zero_iff]
    simpa [DivisorWithCoeffs.coeff_apply] using hΘ01 P
  have hklt : IsKawamataLogTerminal sX n K Θ := hΘls.isKawamataLogTerminal hΘrd hK
  have hAεbig : Aε.toRDivisor.IsBigOver sX :=
    RDivisor.isBigOver_of_isRelativelyAmple sX hGP hAεamp
  have hΘbig : Θ.IsBigOver sX := by
    have hG : (0 : RDivisor X) ≤ (1 - (ε : ℝ)) • (Finsupp.single S (1 : ℝ) : RDivisor X) + B :=
      add_nonneg (smul_nonneg (by linarith) (Finsupp.single_nonneg.2 zero_le_one)) hB
    have h := RDivisor.IsBigOver.add_of_nonneg hAεbig hG
    have e : Θ = Aε.toRDivisor +
        ((1 - (ε : ℝ)) • (Finsupp.single S (1 : ℝ) : RDivisor X) + B) := by
      rw [hΘdef]; abel
    rw [e]; exact h
  have hlinΘ : (Divisor.toRDivisor K + Θ).RLinearlyEquivalent (Divisor.toRDivisor K + Δ) := by
    obtain ⟨k, q, φ, hq⟩ := hAεlin
    refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
    rw [← hq, hA₀R, hΘdef, hΔSAB]
    simp only [sub_smul, one_smul]
    abel
  have hbigΘ : (Divisor.toRDivisor K + Θ).IsBigOver sX := hbig.of_rLinearlyEquivalent hlinΘ
  obtain ⟨D, hD0, hKD⟩ := hbigΘ.exists_nonneg_rLinearlyEquivalent
  obtain ⟨Y, hYln, hYno, sY, πY, φ, hcomp, hltm⟩ := hC (Spec (.of ℂ)) (𝟙 _) hU X sX sX
    (Category.comp_id sX) K Θ hklt hΘbig D (DivisorWithCoeffs.isEffective_iff_nonneg.2 hD0)
    ((RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 hKD)
  have hπY : πY = sY := by simpa using hcomp
  rw [hπY] at hltm
  refine ⟨Y, hYln, hYno, sY, φ, ?_⟩
  have hYqp := hltm.isQuasiProjectiveVariety_target
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYqp.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hQ := hltm.isQFactorial_target
  have hYn : IsNormalVariety ℂ sY := hQ.1
  have hnef0 : IsRelativelyNef ℂ sX sX (0 : RDivisor X) :=
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp, fun C _ x hx => by
      obtain ⟨_, d, _, _, hxe⟩ := hx
      rw [hxe]; simp⟩
  have hlinΔ :
      (Divisor.toRDivisor K + Δ).RLinearlyEquivalent ((Divisor.toRDivisor K + Θ) - 0) := by
    obtain ⟨k, r, φ', hr⟩ := hlinΘ
    refine ⟨k, fun i => - r i, φ', ?_⟩
    rw [sub_zero]
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [← hr]; abel
  have hneg : RationalMap.IsNegative sX sY sX sY φ (Divisor.toRDivisor K + Δ) :=
    RationalMap.IsNegative.of_rLinearlyEquivalent_sub hXn hQ hltm.isNegative hnef0 hlinΔ
  have hplt : IsPurelyLogTerminal sX Δ := hΔ.isPurelyLogTerminal hΔb (Or.inr ⟨S, hrd⟩)
  have hpltY := hneg.isPurelyLogTerminal_transformDivisor hYn hK hplt
  refine ⟨hΔ.isLogCanonical hΔb hK, hYqp, hQ, hneg, hpltY.isDivisoriallyLogTerminal, ?_⟩
  have hnefΘ := hltm.isRelativelyNef
  have h1 : (Divisor.toRDivisor K + Δ).RLinearlyEquivalentOver sX (Divisor.toRDivisor K + Θ) :=
    (RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 (by
      obtain ⟨k, r, φ', hr⟩ := hlinΘ
      refine ⟨k, fun i => - r i, φ', ?_⟩
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [← hr]; abel)
  have h2 := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
    (𝟙 (Spec (.of ℂ))) hXn hYn (Category.comp_id sX) (Category.comp_id sY)
    hneg.isBirationalContractionOver h1
  have h3 := (RDivisor.rLinearlyEquivalentOver_spec_iff sY _ _).1 h2
  exact isRelativelyNef_of_rLinearlyEquivalent hnefΘ h3

end MMP.BCHM
