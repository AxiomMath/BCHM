module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.MMPWithScaling
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Singularities.Dlt.BoundaryLowering
public import MMP.AlgebraicGeometry.MMP.Termination.SpecialTermination
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.DltScalingStepExists
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.SequenceCoefficients
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.SequenceReducedBoundary
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.SequenceBigness
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.SequenceAugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.CompositeNegative
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.AntiAmpleContainsExceptional
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors
public import MMP.AlgebraicGeometry.Divisor.Birational.IsoInCodimOnePushforward
public import MMP.AlgebraicGeometry.MMP.Flip.FlipAntiAmpleTransfer
public import MMP.AlgebraicGeometry.Singularities.DltFloor.PrimeFloorPlt
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.Divisor.Birational.IsoLocusPushforward
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.MMP.Flip.RelativePicardNumberOne
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreLift
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreDominatedPoint
public import MMP.AlgebraicGeometry.GenericFibre.Cartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime

/-!
# A special minimal model program with scaling terminates

Suppose that `BCHM.ExistenceOfPlFlips n` and `BCHM.SpecialFiniteness n` hold, where `n ≥ 1`. Let
`U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial normal
variety `X` of dimension `n`, and `(X, Δ + C)` a dlt pair with `Δ = A + B`, `S = ⌊Δ⌋`, `A ≥ 0` big
over `U` without common components with `S`, `B ≥ 0` and `C ≥ 0`, such that `𝐁₊(A/U)` contains no
non-klt centre of `(X, Δ + C)` and `K_X + Δ + C` is nef over `U`. If `K_X + Δ ∼_{ℝ,U} D + α C` for
an `ℝ`-divisor `D ≥ 0` supported in `S` and a real `α ≥ 0`, then `K_X + Δ` has a log terminal model
`φ : X ⤏ Y` over `U` whose exceptional prime divisors are components of `D`, and `𝐁₊(φ_* A/U)`
contains no non-klt centre of `(Y, φ_* Δ)`.

The proof runs the `(K_X + Δ)`-minimal model program over `U` with scaling of `C`. Every curve
contracted by a step lies in `Supp D ⊆ S`, so each step is a divisorial contraction of a component
of `D` or the flip of a pl-flipping contraction (which exists by `ExistenceOfPlFlips n`), and no
step is an isomorphism near the transform of `S`; by `SpecialFiniteness n` the program terminates.

## Main results

* `BCHM.ExistenceOfPlFlips.exists_isLogTerminalModel_of_rLinearlyEquivalentOver`

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, as in `BCHM.ExistenceOfPlFlips` and
`BCHM.SpecialFiniteness`; `U` is a normal projective variety, `π` is projective and lies over `ℂ`,
and so does `π_Y : Y ⟶ U`. The dimension of `X` is recorded by the canonical divisor `K` of
dimension `n` (`Mori.Divisor.IsCanonicalDivisor` contains `dim X = n`). The variety `X` is assumed
`ℚ`-factorial, as the minimal model program with scaling requires.

The boundary is written `A + B`. The reduced divisor `S = ⌊A + B⌋` enters through the support of
`Mori.DivisorWithCoeffs.roundDown (A + B)`: `A` has no common component with `S` when the supports
of `A` and `⌊A + B⌋` are disjoint, and `Supp D ⊆ S` is the inclusion of the support of `D` in that
of `⌊A + B⌋`. A prime divisor `P` is `φ`-exceptional when `φ_* P = 0`.

"`𝐁₊(A/U)` contains no non-klt centre of `(X, Θ)`" says that no `Z` with
`BCHM.IsNonKltCentre sX Θ Z` is contained in `𝐁₊(A/U)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Seq

open MMP.Fourfold

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ C : RDivisor X}

/-- The data of the `i`-th step of a `MMPWithScaling` satisfy `IsMMPStep` for the divisor
`Kᵢ + Δᵢ`, if `(Xᵢ, Δᵢ)` is dlt. -/
private theorem isMMPStep_aux' (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) < P.n)
    (hdlt : IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i)) :
    IsMMPStep (modelStr sX P.sY i) sU (P.sZ i) (P.sY i) (modelMap π P.πY i) d
      (divisorSeq K P.KY i) (divisorSeq Δ P.ΔY i) (P.R i) (P.f i) (P.πZ i) (P.fp i) (P.φ i) := by
  have hin : ((i + 1 : ℕ) : ℕ∞) ≤ P.n := Order.add_one_le_of_lt hi
  have hile : (i : ℕ∞) ≤ P.n := hi.le
  have hXp : Mori.IsProjectiveVariety ℂ (modelStr sX P.sY i) :=
    Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective i hile)
      (P.comp_eq i hile)
  have hYp : Mori.IsProjectiveVariety ℂ (P.sY i) :=
    Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective (i + 1) hin)
      (P.comp_eq (i + 1) hin)
  have hK : Divisor.IsCanonicalDivisor (modelStr sX P.sY i) d (divisorSeq K P.KY i) := by
    cases i with
    | zero => exact P.isLogCanonical.2.1
    | succ j => exact P.isCanonicalDivisor j hile
  have hQ := P.isQFactorial i hile
  have hc := P.isContractionOfExtremalRay i hi
  refine ⟨hXp, hU', hdlt.isLogCanonical hK (hQ.isCartierCombination _), hQ, P.isNegative i hi, hc,
    ⟨((Mori.isProjectiveVariety_iff ..).1 hYp).1, inferInstance⟩, ?_, ?_, P.divisorial_or_flip i hi⟩
  · show P.fp i ≫ P.sZ i = P.sY i
    rw [← hc.comp_eq_target, ← Category.assoc, P.fp_comp_eq i hi]
    exact P.comp_eq (i + 1) hin
  · rcases P.divisorial_or_flip i hi with ⟨-, h, -⟩ | h
    · haveI := h
      exact Stacks.FiniteMorphismProjective.isProjective_of_isFinite (P.fp i)
    · exact h.isGrothendieckProjective

/-- Every model `Xᵢ`, `i ≤ n`, of a `MMPWithScaling` from a dlt pair carries a dlt pair. -/
private theorem isDivisoriallyLogTerminal_aux' (hU' : Mori.IsProjectiveVariety ℂ sU)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (P : MMPWithScaling sX sU π d K Δ C) :
    ∀ i : ℕ, (i : ℕ∞) ≤ P.n →
      IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i)
  | 0, _ => hΔ
  | i + 1, hi => by
    have hi' : (i : ℕ∞) < P.n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) hi
    haveI : LocallyOfFiniteType (P.sY i) := P.locallyOfFiniteType (i + 1)
    have h := (isMMPStep_aux' hU' P hi'
      (isDivisoriallyLogTerminal_aux' hU' hΔ P i hi'.le)
      ).isDivisoriallyLogTerminal_transformDivisor
      (isDivisoriallyLogTerminal_aux' hU' hΔ P i hi'.le)
    rw [← P.ΔY_eq i hi'] at h
    exact h

/-- The models `Xᵢ`, `i ≤ n`, are projective varieties. -/
private theorem isProjectiveVariety_aux' (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) ≤ P.n) :
    Mori.IsProjectiveVariety ℂ (modelStr sX P.sY i) :=
  Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective i hi) (P.comp_eq i hi)

/-- The models `Xᵢ`, `i ≤ n`, are normal varieties. -/
private theorem isNormalVariety_aux' (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) ≤ P.n) :
    IsNormalVariety ℂ (modelStr sX P.sY i) :=
  ⟨((Mori.isProjectiveVariety_iff ..).1 (isProjectiveVariety_aux' hU' P hi)).1, inferInstance⟩

/-- The first `N` steps of a `MMPWithScaling` for `K + Δ` form an `MMPSequence` for `K + Δ`. -/
private noncomputable def toMMPSequence' (hU : IsNormalVariety ℂ sU)
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {N : ℕ} (hN : (N : ℕ∞) ≤ P.n) :
    MMPSequence sX sU π d K Δ where
  N := N
  Y := P.Y
  sY := P.sY
  isIntegral := P.isIntegral
  compactSpace := P.compactSpace
  isLocallyNoetherian := P.isLocallyNoetherian
  isNormal := P.isNormal
  locallyOfFiniteType := P.locallyOfFiniteType
  πY := P.πY
  KY := P.KY
  ΔY := P.ΔY
  R := P.R
  Z := P.Z
  sZ := P.sZ
  πZ := P.πZ
  f := P.f
  fY := P.fp
  φ := P.φ
  isNormalVariety_base := hU
  isProjectiveVariety_base := hU'
  isLogCanonical :=
    hΔ.isLogCanonical P.isLogCanonical.2.1
      ((P.isQFactorial 0 (by simp)).isCartierCombination _)
  isNormalVariety := fun i hi => isNormalVariety_aux' hU' P (le_trans (by exact_mod_cast hi) hN)
  isProjectiveVariety := fun i hi =>
    isProjectiveVariety_aux' hU' P (le_trans (by exact_mod_cast hi) hN)
  isQFactorial := fun i hi => P.isQFactorial i (le_trans (by exact_mod_cast hi) hN)
  comp_eq := fun i hi => P.comp_eq i (le_trans (by exact_mod_cast hi) hN)
  isMMPStep := fun i hi =>
    isMMPStep_aux' hU' P (lt_of_lt_of_le (by exact_mod_cast hi) hN)
      (isDivisoriallyLogTerminal_aux' hU' hΔ P i
        (le_trans (by exact_mod_cast hi.le) hN))
  fY_comp_eq := fun i hi => P.fp_comp_eq i (lt_of_lt_of_le (by exact_mod_cast hi) hN)
  ΔY_eq := fun i hi => P.ΔY_eq i (lt_of_lt_of_le (by exact_mod_cast hi) hN)

/-- The canonical divisor of the `N`-th model. -/
private theorem canonical_at (P : MMPWithScaling sX sU π d K Δ C) {N : ℕ}
    (hN : (N : ℕ∞) ≤ P.n) :
    Divisor.IsCanonicalDivisor (modelStr sX P.sY N) d (divisorSeq K P.KY N) := by
  cases N with
  | zero => exact P.isLogCanonical.2.1
  | succ j => exact P.isCanonicalDivisor j hN

/-- The transforms of divisors of `X` along the steps of a `MMPWithScaling`. -/
private noncomputable def tau (P : MMPWithScaling sX sU π d K Δ C) :
    ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)
  | 0 => AddMonoidHom.id _
  | i + 1 => (Mori.RationalMap.transformDivisor (P.φ i)).comp (tau P i)

/-- The transforms of a divisor with coefficients in `R` along the steps. -/
private noncomputable def trans (P : MMPWithScaling sX sU π d K Δ C) {R : Type*}
    [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    ∀ i, DivisorWithCoeffs R (modelSeq X P.Y i)
  | 0 => D
  | i + 1 => Mori.RationalMap.transformDivisor (P.φ i) (trans P D i)

private theorem tau_apply (P : MMPWithScaling sX sU π d K Δ C) (D : Divisor X) :
    ∀ i, tau P i D = trans P D i
  | 0 => rfl
  | i + 1 => by
    show Mori.RationalMap.transformDivisor (P.φ i) (tau P i D) = _
    rw [tau_apply P D i]
    rfl

private theorem transform_toMMPSequence_eq (hU : IsNormalVariety ℂ sU)
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {N : ℕ} (hN : (N : ℕ∞) ≤ P.n) {R : Type*}
    [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    ∀ i, (toMMPSequence' hU hU' hΔ P hN).transform D i = trans P D i
  | 0 => rfl
  | i + 1 => by
    show Mori.RationalMap.transformDivisor (P.φ i)
      ((toMMPSequence' hU hU' hΔ P hN).transform D i) = _
    rw [transform_toMMPSequence_eq hU hU' hΔ P hN D i]
    rfl

/-- The transform of a prime divisor along a sequence of steps is `0` or a prime divisor. -/
private theorem transform_single_cases {R : Type} [Semiring R] [Nontrivial R]
    (S : MMPSequence sX sU π d K Δ) (E : Mori.PrimeDivisor X) :
    ∀ i, S.transform (Finsupp.single E (1 : R)) i = 0 ∨
      ∃ Q, S.transform (Finsupp.single E (1 : R)) i = Finsupp.single Q 1
  | 0 => Or.inr ⟨E, rfl⟩
  | i + 1 => by
    have h : S.transform (Finsupp.single E (1 : R)) (i + 1) =
        Mori.RationalMap.transformDivisor (S.φ i) (S.transform (Finsupp.single E (1 : R)) i) :=
      rfl
    rcases transform_single_cases (R := R) S E i with h0 | ⟨Q, hQ⟩
    · left; rw [h, h0]; exact map_zero _
    · have h' : S.transform (Finsupp.single E (1 : R)) (i + 1) =
          (Mori.RationalMap.transformPrimeDivisor (S.φ i) Q).elim 0 (Finsupp.single · 1) := by
        rw [h, hQ, Mori.RationalMap.transformDivisor_single]
      rcases hq : Mori.RationalMap.transformPrimeDivisor (S.φ i) Q with _ | Q'
      · left; rw [hq] at h'; exact h'
      · right; rw [hq] at h'; exact ⟨Q', h'⟩

/-- A prime divisor of `X` which is contracted along the sequence is a component of `D`, if at
each step the contracted prime divisors are components of the transform of `D`. -/
private theorem mem_support_of_transform_eq_zero {R : Type} [Semiring R] [Nontrivial R]
    (S : MMPSequence sX sU π d K Δ) {D : RDivisor X}
    (hL2 : ∀ i, i < S.N → ∀ Q : Mori.PrimeDivisor (modelSeq X S.Y i),
      Mori.RationalMap.transformPrimeDivisor (S.φ i) Q = none → S.transform D i Q ≠ 0)
    (E : Mori.PrimeDivisor X) :
    ∀ i, i ≤ S.N → S.transform (Finsupp.single E (1 : R)) i = 0 → E ∈ D.support
  | 0, _, h0 => by
    exact absurd h0 (Finsupp.single_ne_zero.2 one_ne_zero)
  | i + 1, hi, h0 => by
    have hi' : i < S.N := hi
    rcases transform_single_cases (R := R) S E i with h1 | ⟨Q, hQ⟩
    · exact mem_support_of_transform_eq_zero S hL2 E i hi'.le h1
    · have hnone : Mori.RationalMap.transformPrimeDivisor (S.φ i) Q = none := by
        by_contra hne
        obtain ⟨Q', hQ'⟩ := Option.ne_none_iff_exists'.1 hne
        have h2 : S.transform (Finsupp.single E (1 : R)) (i + 1) = Finsupp.single Q' 1 := by
          show Mori.RationalMap.transformDivisor (S.φ i)
            (S.transform (Finsupp.single E (1 : R)) i) = _
          rw [hQ, Mori.RationalMap.transformDivisor_single_of_eq_some hQ']
        rw [h0] at h2
        exact (Finsupp.single_ne_zero.2 one_ne_zero) h2.symm
      have hne := hL2 i hi' Q hnone
      obtain ⟨P0, -, hcoef⟩ := S.exists_primeDivisor_transform_apply_eq (Nat.zero_le i) hi'.le Q
      have h1' := hcoef (Finsupp.single E (1 : R))
      rw [hQ] at h1'
      let P0' : Mori.PrimeDivisor X := P0
      have hP0E : P0' = E := by
        have h3 : (Finsupp.single Q (1 : R)) Q = (Finsupp.single E (1 : R)) P0' := h1'
        rw [Finsupp.single_eq_same] at h3
        by_contra hne'
        classical
        rw [Finsupp.single_apply, if_neg (Ne.symm hne')] at h3
        exact one_ne_zero h3
      have h2 : (S.transform D i) Q = D P0' := hcoef D
      rw [hP0E] at h2
      rw [Finsupp.mem_support_iff]
      intro h4
      exact hne (h2.trans h4)

end Seq

section Composite

open MMP.Fourfold Helpers_lem_bnv_negative_perturbation

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- Adding a real combination of principal divisors preserves relative nefness. -/
private theorem isRelativelyNef_add_sum_principal' {W V : Scheme.{0}}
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

/-- The push-forward of a canonical divisor along an `IsMMPStep` is canonical. -/
private theorem isCanonicalDivisor_transformDivisor_step'
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : MMP.Fourfold.IsQFactorial sY) {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor sY n)
    {K' : Divisor X} (hK' : K'.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K') := by
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  have hbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    hφ.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hdimW : topologicalKrullDim W = n := by
    rw [← hK'.topologicalKrullDim_eq]
    haveI := hWp.1
    haveI := hXn.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdimW
  obtain ⟨KW, hKW, hpKW⟩ :=
    MMP.Fourfold.Oai4C1.Main.exists_isCanonicalDivisor_transformDivisor_eq hXn hWp
      hpq.isBirationalMorphism_fst hK' hK₀
  have hKW' : KW.IsCanonicalDivisor (q ≫ sY) n := by rwa [hss]
  have hq := MMP.Fourfold.Oai4C1.Main.isCanonicalDivisor_transformDivisor hYn hWq
    hpq.isBirationalMorphism_snd hKY hKW'
  have h1 := hpq.transformDivisor_snd_eq hXn hYn hbc (Divisor.toRDivisor KW)
  rw [transformDivisor_toRDivisor_aux', transformDivisor_toRDivisor_aux', hpKW,
    transformDivisor_toRDivisor_aux'] at h1
  have h2 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW =
      Mori.RationalMap.transformDivisor φ K' := by
    exact Divisor.toRDivisor_injective h1
  rw [← h2]
  exact hq

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Each step of a sequence is a dominant rational map. -/
private theorem phi_isDominant' (S : MMPSequence sX sU π d K Δ) {m : ℕ} (hm : m < S.N) :
    (S.φ m).IsDominant := by
  have hb : Mori.RationalMap.IsBirational (S.φ m) := by
    rcases (S.isMMPStep m hm).divisorial_or_flip with ⟨-, -, h⟩ | h
    · exact h.1
    · exact h.isFlip.isModificationOf.1
  obtain ⟨e, he⟩ := hb
  rw [← he]
  haveI : IsDominant e.toPartialMap.hom := by
    change IsDominant (e.iso.hom ≫ e.target.ι)
    haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    infer_instance
  exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)

/-- The composite of a sequence of steps starts with the first step. -/
private theorem composite_succ' (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) :
    haveI := phi_isDominant' S (lt_of_lt_of_le hij hj)
    S.composite i j hij.le hj = (S.φ i).comp (S.composite (i + 1) j hij hj) := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_succ_left]

private theorem composite_self' (S : MMPSequence sX sU π d K Δ) {j : ℕ} (hj : j ≤ S.N) :
    S.composite j j le_rfl hj = Scheme.RationalMap.id _ := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_self]

/-- The composite of a single step is the step. -/
private theorem composite_one' (S : MMPSequence sX sU π d K Δ) {i : ℕ} (hj : i + 1 ≤ S.N) :
    S.composite i (i + 1) (Nat.le_succ i) hj = S.φ i := by
  haveI := phi_isDominant' S (lt_of_lt_of_le (Nat.lt_succ_self i) hj)
  rw [composite_succ' S (Nat.lt_succ_self i) hj, composite_self' S hj]
  exact Scheme.RationalMap.comp_id (S.φ i)

/-- Each step of a sequence is a birational contraction over `U`. -/
private theorem step_isBirationalContractionOver' (S : MMPSequence sX sU π d K Δ) {i : ℕ}
    (hi : i < S.N) :
    BCHM.RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (S.πY i) (S.φ i) := by
  have := (S.isMMPStep i hi).isBirationalContractionOver
  rwa [S.fY_comp_eq i hi] at this

/-- The composite `ψᵢ,j` of the steps `φᵢ, …, φ_{j-1}`, `i < j`, is a birational contraction
over `U`. -/
private theorem composite_isBirationalContractionOver' (S : MMPSequence sX sU π d K Δ) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N),
      BCHM.RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (modelMap π S.πY j)
        (S.composite i j (by omega) hj)
  | 0, i, j, hi, hj => by
    subst hi
    have hi' : i < S.N := by omega
    show BCHM.RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (S.πY i)
      (S.composite i (i + 1) (Nat.le_succ i) hj)
    rw [composite_one' S hj]
    have := (S.isMMPStep i hi').isBirationalContractionOver
    rw [S.fY_comp_eq i hi'] at this
    exact this
  | m + 1, i, j, hi, hj => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant' S hi'
    rw [composite_succ' S (by omega : i < j) hj]
    haveI : IsSeparated sU := S.isProjectiveVariety_base.toIsSeparated
    haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    have h1 := (S.isMMPStep i hi').isBirationalContractionOver
    rw [S.fY_comp_eq i hi'] at h1
    exact BCHM.RationalMap.IsBirationalContractionOver.comp h1
      (composite_isBirationalContractionOver' S m (i + 1) j (by omega) hj)
      (S.isNormalVariety i hi'.le)

/-- The push-forward along the composite `ψᵢ,j` of a family of divisors compatible with the
steps is the `j`-th divisor of the family. -/
private theorem composite_transformDivisor' (S : MMPSequence sX sU π d K Δ) {R : Type}
    [AddCommMonoid R] (B : ∀ k, DivisorWithCoeffs R (modelSeq X S.Y k))
    (hB : ∀ k, k < S.N → B (k + 1) = Mori.RationalMap.transformDivisor (S.φ k) (B k)) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N),
      Mori.RationalMap.transformDivisor (S.composite i j (by omega) hj) (B i) = B j
  | 0, i, j, hi, hj => by
    subst hi
    have hi' : i < S.N := by omega
    show Mori.RationalMap.transformDivisor (S.composite i (i + 1) (Nat.le_succ i) hj) (B i) =
      B (i + 1)
    rw [composite_one' S hj]
    exact (hB i hi').symm
  | m + 1, i, j, hi, hj => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant' S hi'
    haveI : Scheme.RationalMap.IsDominant
        (show (modelSeq X S.Y i).RationalMap (modelSeq X S.Y (i + 1)) from S.φ i) :=
      phi_isDominant' S hi'
    rw [composite_succ' S (by omega : i < j) hj]
    have h1 := step_isBirationalContractionOver' S hi'
    have key := BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_comp
      (S.isNormalVariety i hi'.le) (S.isNormalVariety (i + 1) (by omega))
      (S.isNormalVariety j (by omega)) h1
      (composite_isBirationalContractionOver' S m (i + 1) j (by omega) hj) (B i)
    have ih := composite_transformDivisor' S B hB m (i + 1) j (by omega) hj
    exact key.trans ((congrArg (Mori.RationalMap.transformDivisor
      (S.composite (i + 1) j (by omega) hj)) (hB i hi')).symm.trans ih)

/-- Push-forward along the composite `ψᵢ,j` preserves canonical divisors, given canonical
divisors of the intermediate models. -/
private theorem composite_isCanonicalDivisor' (S : MMPSequence sX sU π d K Δ)
    (KY : ∀ i, Divisor (S.Y i))
    (hKY : ∀ i, i + 1 ≤ S.N → (KY i).IsCanonicalDivisor (S.sY i) d) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N) (K' : Divisor (modelSeq X S.Y i)),
      Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d K' →
      Divisor.IsCanonicalDivisor (modelStr sX S.sY j) d
        (Mori.RationalMap.transformDivisor (S.composite i j (by omega) hj) K')
  | 0, i, j, hi, hj, K', hK' => by
    subst hi
    have hi' : i < S.N := by omega
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    show Divisor.IsCanonicalDivisor (S.sY i) d
      (Mori.RationalMap.transformDivisor (S.composite i (i + 1) (Nat.le_succ i) hj) K')
    rw [composite_one' S hj]
    exact isCanonicalDivisor_transformDivisor_step' (S.isMMPStep i hi')
      (S.isQFactorial (i + 1) hj) (hKY i hj) hK'
  | m + 1, i, j, hi, hj, K', hK' => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant' S hi'
    haveI : Scheme.RationalMap.IsDominant
        (show (modelSeq X S.Y i).RationalMap (modelSeq X S.Y (i + 1)) from S.φ i) :=
      phi_isDominant' S hi'
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    have hK1 := isCanonicalDivisor_transformDivisor_step' (S.isMMPStep i hi')
      (S.isQFactorial (i + 1) (by omega)) (hKY i (by omega)) hK'
    have ih := composite_isCanonicalDivisor' S KY hKY m (i + 1) j (by omega) hj _ hK1
    have key := BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_comp
      (S.isNormalVariety i hi'.le) (S.isNormalVariety (i + 1) (by omega))
      (S.isNormalVariety j (by omega)) (step_isBirationalContractionOver' S hi')
      (composite_isBirationalContractionOver' S m (i + 1) j (by omega) hj) K'
    rw [composite_succ' S (by omega : i < j) hj]
    exact key ▸ ih

/-- The transform along the identity is the identity. -/
private theorem transformDivisor_id_aux' {Z : Scheme.{0}} [IsReduced Z]
    [IsSeparated (Z ↘ Limits.terminal Scheme)] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    Mori.RationalMap.transformDivisor (Scheme.RationalMap.id Z) D = D := by
  have hφ : Mori.RationalMap.transformPrimeDivisor (X := Z) (Scheme.RationalMap.id Z) = some :=
    funext fun G =>
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (𝟙 Z) G G).mpr rfl
  change DivisorWithCoeffs.mapPrimeDivisors _ D = D
  rw [hφ]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' hD hD' => rw [map_add, hD, hD']
  | single G r => rw [DivisorWithCoeffs.mapPrimeDivisors_single]; rfl

/-- The push-forward along the composite `ψ₀ⱼ` of a compatible family of divisors. -/
private theorem composite_transformDivisor_zero (S : MMPSequence sX sU π d K Δ)
    [IsSeparated (X ↘ Limits.terminal Scheme)] {R : Type} [AddCommMonoid R]
    (B : ∀ k, DivisorWithCoeffs R (modelSeq X S.Y k))
    (hB : ∀ k, k < S.N → B (k + 1) = Mori.RationalMap.transformDivisor (S.φ k) (B k)) :
    ∀ j (hj : j ≤ S.N),
      Mori.RationalMap.transformDivisor (S.composite 0 j (Nat.zero_le _) hj) (B 0) = B j
  | 0, hj => by
    rw [composite_self' S hj]
    exact transformDivisor_id_aux' (Z := X) _
  | j + 1, hj => composite_transformDivisor' S B hB j 0 (j + 1) (by omega) hj

/-- Push-forward along the composite `ψ₀ⱼ` preserves canonical divisors. -/
private theorem composite_isCanonicalDivisor_zero (S : MMPSequence sX sU π d K Δ)
    [IsSeparated (X ↘ Limits.terminal Scheme)] (hK : K.IsCanonicalDivisor sX d)
    (KY : ∀ i, Divisor (S.Y i))
    (hKY : ∀ i, i + 1 ≤ S.N → (KY i).IsCanonicalDivisor (S.sY i) d) :
    ∀ j (hj : j ≤ S.N), Divisor.IsCanonicalDivisor (modelStr sX S.sY j) d
        (Mori.RationalMap.transformDivisor (S.composite 0 j (Nat.zero_le _) hj) K)
  | 0, hj => by
    rw [composite_self' S hj]
    change Divisor.IsCanonicalDivisor sX d
      (Mori.RationalMap.transformDivisor (Scheme.RationalMap.id X) K)
    rw [transformDivisor_id_aux' (Z := X)]
    exact hK
  | j + 1, hj => composite_isCanonicalDivisor' S KY hKY j 0 (j + 1) (by omega) hj K hK

end Composite

section StepLemmas

open MMP.Fourfold

/-- If `φ : X ⤏ Y` is a birational map over `U` and `X ⟶ U` is dominant, then so is `Y ⟶ U`. -/
private theorem isDominant_of_isOver_isBirational_aux' {X Y U : Scheme.{0}}
    {φ : X.RationalMap Y} (hφ : MMP.Mori.RationalMap.IsBirational φ) {π : X ⟶ U} {πY : Y ⟶ U}
    [IsDominant π] (h : MMP.Flips.RationalMap.IsOver π πY φ) : IsDominant πY := by
  obtain ⟨e, rfl⟩ := hφ
  unfold MMP.Flips.RationalMap.IsOver at h
  rw [← Scheme.RationalMap.compHom_toRationalMap] at h
  have h2 : (e.toPartialMap.compHom πY).toRationalMap = π.toPartialMap.toRationalMap := h
  rw [Scheme.PartialMap.toRationalMap_eq_iff] at h2
  obtain ⟨W, hW, hWl, hWr, heq⟩ := h2
  refine ⟨?_⟩
  have e1 : (π.toPartialMap.restrict W hW hWr).hom = W.ι ≫ π := by
    simp [Scheme.PartialMap.restrict, Scheme.Hom.toPartialMap]
    erw [← Category.assoc, Scheme.homOfLE_ι]
  have e2 : ((e.toPartialMap.compHom πY).restrict W hW hWl).hom =
      (X.homOfLE hWl ≫ e.toPartialMap.hom) ≫ πY := by
    simp [Scheme.PartialMap.restrict, Scheme.PartialMap.compHom]
    rfl
  rw [e1, e2] at heq
  have hπ : DenseRange π := IsDominant.denseRange (f := π)
  have himg : Dense (π '' (W : Set X)) := hπ.dense_image π.continuous hW
  have hr : π '' (W : Set X) ⊆ Set.range (W.ι ≫ π) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hs : Set.range ((X.homOfLE hWl ≫ e.toPartialMap.hom) ≫ πY) ⊆ Set.range πY := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(X.homOfLE hWl ≫ e.toPartialMap.hom) x, rfl⟩
  rw [heq] at hs
  exact (himg.mono hr).mono hs

/-- The push-forward along an `IsMMPStep` of a divisor big over `U` is big over `U`. -/
private theorem isBigOver_transformDivisor_step {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {A : RDivisor X} (hbig : A.IsBigOver π) :
    RDivisor.IsBigOver (fY ≫ πZ) (Mori.RationalMap.transformDivisor φ A) := by
  obtain ⟨H, hH, D, hD0, -, hlin⟩ :=
    h.exists_isRelativelyAmple_rLinearlyEquivalentOver_add_transformDivisor hbig
      (ι := Empty) (T := fun e => e.elim) (fun e => e.elim)
  have hbc := h.isBirationalContractionOver
  haveI : IsDominant π := hbig.2.1
  haveI hdom : IsDominant (fY ≫ πZ) :=
    isDominant_of_isOver_isBirational_aux' hbc.isBirational hbc.isOver
  have hproj : MMP.IsGrothendieckProjective (fY ≫ πZ) := hbc.isGrothendieckProjective_target
  have hnn : 0 ≤ Mori.RationalMap.transformDivisor φ D :=
    Mori.RationalMap.transformDivisor_nonneg φ hD0
  exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add
    h.isContractionOfExtremalRay.isNormalVariety_base.1 (fY ≫ πZ) hproj hH hnn hlin

open Classical in
/-- The coefficients of a push-forward: the coefficient at `E` collects the coefficients of the
prime divisors whose transform is `E`. -/
private theorem coeff_transformDivisor_aux' {X' Y' : Scheme.{0}} {R : Type*} [AddCommMonoid R]
    (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X') (E : Mori.PrimeDivisor Y') :
    Mori.RationalMap.transformDivisor φ D E =
      D.sum fun P r => if Mori.RationalMap.transformPrimeDivisor φ P = some E then r else 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' =>
    rw [map_add, Finsupp.add_apply, h, h', Finsupp.sum_add_index'] <;> intros <;> split_ifs <;>
      simp
  | single P r =>
    rw [Finsupp.sum_single_index (by split_ifs <;> rfl),
      Mori.RationalMap.transformDivisor_single]
    rcases hP : Mori.RationalMap.transformPrimeDivisor φ P with _ | E'
    · simp
    · by_cases hE : E' = E
      · subst hE; simp
      · simp [Finsupp.single_apply, hE]

/-- If `P` is the only prime divisor transformed to `Q`, the coefficient of `φ_* D` at `Q` is the
coefficient of `D` at `P`. -/
private theorem transformDivisor_apply_of_existsUnique' {X' Y' : Scheme.{0}} {R : Type*}
    [AddCommMonoid R] (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X')
    {Q : Mori.PrimeDivisor Y'} {P : Mori.PrimeDivisor X'}
    (hP : Mori.RationalMap.transformPrimeDivisor φ P = some Q)
    (hu : ∀ P', Mori.RationalMap.transformPrimeDivisor φ P' = some Q → P' = P) :
    Mori.RationalMap.transformDivisor φ D Q = D P := by
  classical
  rw [coeff_transformDivisor_aux']
  rw [Finsupp.sum, Finset.sum_eq_single P]
  · simp [hP]
  · intro P' _ hne
    have : ¬ Mori.RationalMap.transformPrimeDivisor φ P' = some Q := fun h => hne (hu P' h)
    simp [this]
  · intro hP0
    simp only [Finsupp.mem_support_iff, not_not] at hP0
    simp [hP0]

/-- Push-forward along a map for which every prime divisor of the target has exactly one
preimage commutes with round-down. -/
private theorem transformDivisor_roundDown_aux' {X' Y' : Scheme.{0}}
    (φ : X'.RationalMap Y')
    (h : ∀ Q : Mori.PrimeDivisor Y',
      ∃! P : Mori.PrimeDivisor X', Mori.RationalMap.transformPrimeDivisor φ P = some Q)
    (D : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.roundDown D) =
      DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor φ D) := by
  ext Q
  obtain ⟨P, hP, hu⟩ := h Q
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_apply,
    DivisorWithCoeffs.coeff_apply, transformDivisor_apply_of_existsUnique' φ _ hP hu,
    transformDivisor_apply_of_existsUnique' φ _ hP hu, ← DivisorWithCoeffs.coeff_apply,
    ← DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_roundDown]

/-- Push-forward preserves the inclusion of supports, along a map for which every prime divisor
of the target has exactly one preimage. -/
private theorem support_transformDivisor_subset {X' Y' : Scheme.{0}} {R R' : Type*}
    [AddCommMonoid R] [AddCommMonoid R'] (φ : X'.RationalMap Y')
    (h : ∀ Q : Mori.PrimeDivisor Y',
      ∃! P : Mori.PrimeDivisor X', Mori.RationalMap.transformPrimeDivisor φ P = some Q)
    {D : DivisorWithCoeffs R X'} {S : DivisorWithCoeffs R' X'} (hDS : D.support ⊆ S.support) :
    (Mori.RationalMap.transformDivisor φ D).support ⊆
      (Mori.RationalMap.transformDivisor φ S).support := by
  intro Q hQ
  obtain ⟨P, hP, hu⟩ := h Q
  rw [Finsupp.mem_support_iff, transformDivisor_apply_of_existsUnique' φ _ hP hu] at hQ
  rw [Finsupp.mem_support_iff, transformDivisor_apply_of_existsUnique' φ _ hP hu]
  exact Finsupp.mem_support_iff.1 (hDS (Finsupp.mem_support_iff.2 hQ))

/-- The target of an `IsMMPStep` has the dimension of its source. -/
private theorem topologicalKrullDim_target_step
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : MMP.Fourfold.IsQFactorial sY) : topologicalKrullDim Y = n := by
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    hφ.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : IsIntegral X := hXn.1.toIsIntegral
  haveI := hXn.1
  haveI := hYn.1
  haveI := hWp.1
  haveI := hWq.1
  have h1 := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
    hpq.isBirationalMorphism_fst
  have h2 := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
    hpq.isBirationalMorphism_snd
  rw [h2, ← h1]
  exact hφ.isLogCanonical.2.1.topologicalKrullDim_eq

end StepLemmas

section ContractedCurves

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

private theorem genericPoint_notMem_primeDivisor_support {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (P : MMP.Mori.PrimeDivisor X) (h : genericPoint X ∈ P.support) :
    False := by
  have h1 : P.genericPoint ⤳ genericPoint X := by
    rw [specializes_iff_mem_closure]
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact h
  have h2 : genericPoint X ⤳ P.genericPoint := genericPoint_specializes _
  have h3 : P.genericPoint = genericPoint X := (h1.antisymm h2).eq
  have h5 := P.coheight_genericPoint
  rw [h3] at h5
  have h6 : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y hy
    exact genericPoint_specializes y
  rw [h6] at h5
  exact absurd h5 (by decide)

/-- The support of a divisor does not contain the generic point. -/
private theorem genericPoint_notMem_supp {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {R : Type*} [Zero R] (D : DivisorWithCoeffs R X) : genericPoint X ∉ D.supp := by
  intro h
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  exact genericPoint_notMem_primeDivisor_support E hE

private theorem restrict_eq' {X Y : Scheme.{0}} [IsReduced X] [Y.IsSeparated]
    (φ : X.RationalMap Y) (g : X.PartialMap Y) (hg : g.toRationalMap = φ) :
    ∃ h : g.domain ≤ φ.toPartialMap.domain,
      X.homOfLE h ≫ φ.toPartialMap.hom = g.hom := by
  subst hg
  exact ⟨g.le_domain_toRationalMap, Scheme.PartialMap.toPartialMap_toRationalMap_restrict g⟩

/-- If a morphism is an isomorphism near `S` as a rational map, it is an open immersion on an open
neighbourhood of `S`. -/
private theorem exists_isOpenImmersion_of_isIsoNear {X Y : Scheme.{0}} [IsReduced X]
    [Y.IsSeparated] (f : X ⟶ Y) {S : Set X}
    (h : MMP.Mori.RationalMap.IsIsoNear f.toRationalMap S) :
    ∃ O : X.Opens, S ⊆ O ∧ IsOpenImmersion (O.ι ≫ f) := by
  obtain ⟨O, O', hS, ι, g, hg, hO, hcomm⟩ := h
  refine ⟨O, hS, ?_⟩
  obtain ⟨h1, h2⟩ := restrict_eq' _ g hg
  obtain ⟨h1', h2'⟩ := restrict_eq' f.toRationalMap f.toPartialMap rfl
  have e1 : X.homOfLE (hO.trans h1) ≫ f.toRationalMap.toPartialMap.hom = ι.hom ≫ O'.ι := by
    rw [← Scheme.homOfLE_homOfLE X hO h1, Category.assoc, h2]; exact hcomm
  have hOT : O ≤ (Scheme.Hom.toPartialMap f).domain := le_top
  have e2 : X.homOfLE (hOT.trans h1') ≫ f.toRationalMap.toPartialMap.hom = O.ι ≫ f := by
    rw [← Scheme.homOfLE_homOfLE X hOT h1', Category.assoc, h2']
    simp only [Scheme.Hom.toPartialMap]
    rw [← Scheme.homOfLE_ι X (le_top : O ≤ ⊤)]
    rfl
  have : O.ι ≫ f = ι.hom ≫ O'.ι := e2.symm.trans e1
  rw [this]
  infer_instance

/-- The fibre of a proper morphism `f` of `k`-schemes over a closed point is proper over `k`. -/
private theorem isProper_fiberι_comp_aux' {k : Type} [Field k] {X Z : Scheme.{0}}
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ] (f : X ⟶ Z) [IsProper f] (z : Z)
    (hz : IsClosed ({z} : Set Z)) : IsProper (f.fiberι z ≫ f ≫ sZ) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have : LocallyOfFiniteType (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hz
  have : IsFinite (Z.fromSpecResidueField z ≫ sZ) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsProper (f.fiberToSpecResidueField z) :=
    inferInstanceAs (IsProper (Limits.pullback.snd f (Z.fromSpecResidueField z)))
  rw [Scheme.Hom.fiber_fac_assoc]
  infer_instance

/-- An injective morphism `ι : W ⟶ Y` to a separated `k`-scheme of finite type maps a proper curve
of `W` onto a proper curve of `Y`. -/
private theorem isProperCurve_of_injective_aux' {k : Type} [Field k] {W Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY] (ι : W ⟶ Y)
    (hι : Function.Injective ι) (C : ProperCurve (ι ≫ sY)) :
    IsProperCurve sY (ι C.point) := by
  have hφsY : (C.ι ≫ ι) ≫ sY = C.ι ≫ ι ≫ sY := Category.assoc _ _ _
  have : AlgebraicGeometry.IsCurve k ((C.ι ≫ ι) ≫ sY) := hφsY ▸ C.isCurve
  have : IsProper ((C.ι ≫ ι) ≫ sY) := by rw [hφsY]; infer_instance
  have hnc : ¬ ∃ z, Set.range (C.ι ≫ ι) = {z} := by
    rintro ⟨z, hz⟩
    have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (hι (by
      have ha : (C.ι ≫ ι) a ∈ ({z} : Set Y) := hz ▸ ⟨a, rfl⟩
      have hb : (C.ι ≫ ι) b ∈ ({z} : Set Y) := hz ▸ ⟨b, rfl⟩
      simpa using ha.trans hb.symm))⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
    rw [C.dim_eq] at h0
    exact absurd h0 (by decide)
  have hker := C.ker_comp ι
  constructor
  · have h1 := (MMP.Mori.isCurve_imageι_comp sY (C.ι ≫ ι) hnc).topologicalKrullDim_eq_one
    change topologicalKrullDim (C.ι ≫ ι).ker.subscheme = 1 at h1
    rwa [hker] at h1
  · have h1 : IsProper ((C.ι ≫ ι).imageι ≫ sY) := isProper_imageι_comp _ sY
    change IsProper ((C.ι ≫ ι).ker.subschemeι ≫ sY) at h1
    rwa [hker] at h1

/-- **A proper curve contracted by `f` through a point with a generization in its fibre.** -/
private theorem exists_properCurve_isContractedBy_of_specializes' {k : Type} [Field k]
    {X Y : Scheme.{0}} (f : Y ⟶ X) (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    [IsSeparated (f ≫ sX)] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] {c w : Y} (hcw : c ⤳ w) (hne : c ≠ w) (hw : IsClosed ({w} : Set Y))
    (hfc : f c = f w) :
    ∃ C : ProperCurve (f ≫ sX), C.IsContractedBy f ∧ C.point ⤳ w := by
  have hxc : IsClosed ({f w} : Set X) := by simpa using f.isClosedMap _ hw
  let ι := f.fiberι (f w)
  have hsF : IsProper (ι ≫ f ≫ sX) := isProper_fiberι_comp_aux' sX f (f w) hxc
  haveI : IsLocallyNoetherian (f.fiber (f w)) :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ f ≫ sX)
  have hrι : Set.range ι = f ⁻¹' {f w} := f.range_fiberι (f w)
  obtain ⟨η', hη'⟩ : c ∈ Set.range ι := hrι ▸ (show f c ∈ ({f w} : Set X) from hfc)
  obtain ⟨p', hp'⟩ : w ∈ Set.range ι := hrι ▸ (show f w ∈ ({f w} : Set X) from rfl)
  have hemb : Topology.IsEmbedding ι := ι.isEmbedding
  have hη'p' : η' ⤳ p' := by
    rw [← hemb.isInducing.specializes_iff, hη', hp']
    exact hcw
  have hp'c : IsClosed ({p'} : Set (f.fiber (f w))) := by
    have : ({p'} : Set (f.fiber (f w))) = ι ⁻¹' {w} := by
      ext z
      simp [← hp', hemb.injective.eq_iff]
    rw [this]
    exact hw.preimage ι.continuous
  obtain ⟨y, -, hyp', -, hyC⟩ := MMP.Fourfold.exists_isProperCurve_of_specializes
    (ι ≫ f ≫ sX) hη'p' hp'c hp'c (Set.mem_singleton p')
    (fun h => hne (hη'.symm.trans ((congrArg ι (Set.mem_singleton_iff.mp h)).trans hp')))
  let C' : ProperCurve (ι ≫ f ≫ sX) := ⟨y, hyC⟩
  let C : ProperCurve (f ≫ sX) :=
    ⟨ι y, isProperCurve_of_injective_aux' (f ≫ sX) ι hemb.injective C'⟩
  have hrange : Set.range (C'.ι ≫ ι) = closure {ι y} := C'.range_comp ι rfl
  have hclF : closure {ι y} ⊆ f ⁻¹' {f w} := by
    rw [← hrange, ← hrι]
    rintro _ ⟨z, rfl⟩
    exact ⟨C'.ι z, by simp⟩
  have h2 : f (ι y) = f w := hclF (subset_closure rfl)
  refine ⟨C, fun x hx => (hclF hx).trans h2.symm, ?_⟩
  have := hyp'.map ι.continuous
  rwa [hp'] at this

/-- The generic point of a prime divisor `E` lies outside the support of every divisor in which
`E` has coefficient zero. -/
private theorem genericPoint_notMem_supp_of_coeff_eq_zero_aux' {R : Type*} [Zero R]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] {D : DivisorWithCoeffs R Y}
    {E : MMP.Mori.PrimeDivisor Y} (hDE : D.coeff E = 0) : E.genericPoint ∉ D.supp := by
  intro h
  obtain ⟨E', hE', hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E' E hmem] at hE'
  exact hE' hDE

/-- **An exceptional divisor all of whose curves lie in `Supp F`.** If every proper curve
contracted by `f` lies in `Supp F`, every `f`-exceptional prime divisor is a component of `F`. -/
private theorem coeff_ne_zero_of_isExceptionalPrimeDivisor_of_curves
    {k : Type} [Field k] {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (hX : AlgebraicGeometry.IsVariety k sX) {f : X' ⟶ X} {sY : X' ⟶ Spec (.of k)}
    (hsY : f ≫ sX = sY)
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] {F : RDivisor X'}
    (hF : ∀ C : ProperCurve sY, C.IsContractedBy f → C.point ∈ F.supp)
    {E : MMP.Mori.PrimeDivisor X'} (hE : IsExceptionalPrimeDivisor sX f E) :
    F.coeff E ≠ 0 := by
  subst hsY
  intro hcoeff
  obtain ⟨hY, hfb, hp, hexc⟩ := hE
  haveI := hp
  have hYv : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  haveI : IsIntegral X' := hYv.toIsIntegral
  haveI : IsSeparated (f ≫ sX) := hYv.toIsSeparated
  haveI : LocallyOfFiniteType (f ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sX) := hYv.toQuasiCompact
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  haveI : JacobsonSpace X' := LocallyOfFiniteType.jacobsonSpace (f ≫ sX)
  haveI : MMP.Mori.IsVariety k sX := hX
  haveI : MMP.Mori.IsVariety k (f ≫ sX) := hYv
  obtain ⟨n, hn⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim (f ≫ sX)
  have hnX : topologicalKrullDim X = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hfb).trans hn
  have hexc' : topologicalKrullDim (closure ({f E.genericPoint} : Set X)) + 2 ≤ n := by
    rw [← hnX]
    unfold ProperDivisorOver.IsExceptional at hexc
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint] at hexc
    exact hexc
  have hZ : E.support = closure {E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E
  have hgen : E.genericPoint ∈ E.support := by rw [hZ]; exact subset_closure rfl
  have himg : f '' E.support = closure {f E.genericPoint} := by
    refine subset_antisymm ?_ (closure_minimal (Set.singleton_subset_iff.2 ⟨_, hgen, rfl⟩)
      (f.isClosedMap _ (hZ ▸ isClosed_closure)))
    rw [hZ]
    calc f '' closure {E.genericPoint} ⊆ closure (f '' {E.genericPoint}) :=
          image_closure_subset_closure_image f.continuous
      _ = closure {f E.genericPoint} := by rw [Set.image_singleton]
  obtain ⟨U, hUd, hUc⟩ := MMP.Mori.PrimeDivisor.exists_dense_open_forall_exists_curve
    (sW := f ≫ sX) (sX := sX) (sY := f ≫ sX) hYv hX hYv f (𝟙 X') rfl (Category.id_comp _) n hn hn
    E (himg ▸ hexc') ⟨E, by ext x; simp⟩
  have hηF : E.genericPoint ∉ F.supp := genericPoint_notMem_supp_of_coeff_eq_zero_aux' hcoeff
  have hηU : E.genericPoint ∈ (U : Set X') := by
    obtain ⟨z, hzU, hzE⟩ : ((U : Set X') ∩ E.support).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have := hUd hgen
      rw [hne, closure_empty] at this
      exact this
    rw [hZ] at hzE
    exact (specializes_iff_mem_closure.mpr hzE).mem_open U.isOpen hzU
  obtain ⟨w, ⟨⟨hwU, hwE⟩, hwF⟩, hwc⟩ : ((U : Set X') ∩ closure {E.genericPoint} ∩
      (F.supp : Set X')ᶜ ∩ closedPoints X').Nonempty :=
    nonempty_inter_closedPoints ⟨E.genericPoint, ⟨hηU, subset_closure rfl⟩, hηF⟩
      ((U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed).inter
        F.supp.isClosed.isOpen_compl.isLocallyClosed)
  have hwcl : IsClosed ({w} : Set X') := mem_closedPoints_iff.mp hwc
  obtain ⟨c, -, hwcl', hcdim, hcsub, -⟩ := hUc w ⟨hwU, by rw [hZ]; exact hwE⟩ hwcl
  have hcne : c ≠ w := by
    intro h
    have hc : IsClosed ({c} : Set X') := h ▸ hwcl
    have : Subsingleton (curveSubschemeAt c) :=
      ⟨fun a b => (curveSubschemeAtι c).isClosedEmbedding.injective (by
        have ha : curveSubschemeAtι c a ∈ closure ({c} : Set X') :=
          (range_curveSubschemeAtι c) ▸ ⟨a, rfl⟩
        have hb : curveSubschemeAtι c b ∈ closure ({c} : Set X') :=
          (range_curveSubschemeAtι c) ▸ ⟨b, rfl⟩
        rw [hc.closure_eq] at ha hb
        exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology (curveSubschemeAt c)
    rw [hcdim] at h0
    exact absurd h0 (by decide)
  have hcw : c ⤳ w := specializes_iff_mem_closure.mpr hwcl'
  have hfc : f c = f w :=
    hcsub ⟨c, subset_closure rfl, rfl⟩ ⟨w, hwcl', rfl⟩
  obtain ⟨C, hCc, hCw⟩ := exists_properCurve_isContractedBy_of_specializes' f sX hcw hcne hwcl hfc
  have hCnot : C.point ∉ F.supp := fun h => hwF (hCw.mem_closed F.supp.isClosed h)
  exact hCnot (hF C hCc)

private theorem isEmbedding_fiberι' {X Y : Scheme.{0}} (f : X ⟶ Y) (y : Y) :
    Topology.IsEmbedding (f.fiberι y) := by
  have : (f.fiberι y : _ → _) = Subtype.val ∘ f.fiberHomeo y :=
    funext fun x => (f.fiberHomeo_apply y x).symm
  rw [this]
  exact Topology.IsEmbedding.subtypeVal.comp (f.fiberHomeo y).isEmbedding

private theorem topologicalKrullDim_image_of_isEmbedding' {F W : Type*} [TopologicalSpace F]
    [TopologicalSpace W] {e : F → W} (he : Topology.IsEmbedding e) (S : Set F) :
    topologicalKrullDim (e '' S) = topologicalKrullDim S :=
  ((he.homeomorphImage S).isHomeomorph.topologicalKrullDim_eq).symm

private theorem apply_fiberι'' {X Y : Scheme.{0}} (f : X ⟶ Y) (y : Y) (b : f.fiber y) :
    f (f.fiberι y b) = y := by
  have := (f.fiberHomeo y b).2
  rwa [f.fiberHomeo_apply] at this

/-- **Every closed point lies on a contracted proper curve when the target has smaller
dimension.** -/
private theorem exists_properCurve_isContractedBy_through_of_dim_lt {k : Type} [Field k]
    {X Z : Scheme.{0}} {sZ : Z ⟶ Spec (.of k)} {sX : X ⟶ Spec (.of k)}
    (hX : AlgebraicGeometry.IsVariety k sX) (hZ : AlgebraicGeometry.IsVariety k sZ)
    (f : X ⟶ Z) [IsProper f] [IsDominant f] (hf : f ≫ sZ = sX)
    (hdim : topologicalKrullDim Z < topologicalKrullDim X) {w : X}
    (hw : IsClosed ({w} : Set X)) :
    ∃ C : ProperCurve sX, C.IsContractedBy f ∧ C.point ⤳ w := by
  subst hf
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsSeparated (f ≫ sZ) := hX.toIsSeparated
  haveI : LocallyOfFiniteType (f ≫ sZ) := hX.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sZ := hZ.toLocallyOfFiniteType
  obtain ⟨h1, -, -⟩ := MMP.topologicalKrullDim_fiber_of_isDominant k (f ≫ sZ) sZ f rfl
  have hxc : IsClosed ({f w} : Set Z) := by simpa using f.isClosedMap _ hw
  set a := f.asFiber w with ha
  have hZc := irreducibleComponent_mem_irreducibleComponents a
  have hd := h1 (f w) _ hZc
  set e := f.fiberι (f w) with he_def
  have he : Topology.IsEmbedding e := isEmbedding_fiberι' f (f w)
  set S : Set X := e '' irreducibleComponent a with hS_def
  have hSirr : IsIrreducible S :=
    (isIrreducible_irreducibleComponent).image _ he.continuous.continuousOn
  have hwS : w ∈ S := ⟨a, mem_irreducibleComponent, f.fiberι_asFiber w⟩
  have hSf : ∀ s ∈ S, f s = f w := by
    rintro _ ⟨b, -, rfl⟩
    exact apply_fiberι'' f (f w) b
  have hSdim : 0 < topologicalKrullDim S := by
    rw [hS_def, topologicalKrullDim_image_of_isEmbedding' he]
    by_contra hcon
    have hle : topologicalKrullDim (irreducibleComponent a) ≤ 0 := not_lt.mp hcon
    have := add_le_add_left hle (topologicalKrullDim Z)
    rw [zero_add] at this
    exact absurd (hd.trans this) (not_le.mpr hdim)
  have hSnt : ¬ Subsingleton S := by
    intro hsub
    haveI : Nonempty S := ⟨⟨w, hwS⟩⟩
    haveI : DiscreteTopology S := ⟨Subsingleton.elim _ _⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology S
    exact absurd hSdim (not_lt.mpr h0)
  set c := hSirr.genericPoint with hc
  have hcl : closure ({c} : Set X) = closure S := (hSirr.isGenericPoint_genericPoint_closure).def
  have hcw : c ⤳ w := specializes_iff_mem_closure.mpr (by rw [hcl]; exact subset_closure hwS)
  have hcne : c ≠ w := by
    intro h
    apply hSnt
    have hcs : closure S = {w} := by rw [← hcl, h, hw.closure_eq]
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx : (x : X) ∈ ({w} : Set X) := hcs ▸ subset_closure x.2
    have hy : (y : X) ∈ ({w} : Set X) := hcs ▸ subset_closure y.2
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  have hfc : f c = f w := by
    have : closure S ⊆ f ⁻¹' {f w} :=
      closure_minimal (fun s hs => hSf s hs) (hxc.preimage f.continuous)
    have hcc : c ∈ closure S := hcl ▸ subset_closure rfl
    exact this hcc
  exact exists_properCurve_isContractedBy_of_specializes' f sZ hcw hcne hw hfc

private lemma isSeparated_of_isVariety' {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (hX : AlgebraicGeometry.IsVariety k sX) : X.IsSeparated := by
  haveI : IsSeparated sX := hX.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact ⟨this⟩

/-- A closed subset of codimension `≥ 2` of an irreducible space is not everything. -/
private lemma nonempty_compl_of_two_le' {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {V : TopologicalSpace.Closeds T} (h : 2 ≤ closedsCodimension V) :
    ((V.compl : TopologicalSpace.Opens T) : Set T).Nonempty := by
  by_contra hne
  have hall : ∀ x, x ∈ (V : Set T) := fun x ↦ by
    by_contra hx
    exact hne ⟨x, hx⟩
  have h2 := le_closedsCodimension_iff.mp h
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ (fun x _ ↦ hall x)
  have hmax : IsMax (⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ :
      TopologicalSpace.IrreducibleCloseds T) :=
    fun _ _ _ _ ↦ trivial
  rw [codimension_eq_coheight, Order.coheight_eq_zero.mpr hmax] at h2
  exact absurd h2 (by norm_num)

/-- A contraction is dominant. -/
private theorem isDominant_of_isContraction {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : Y ⟶ X}
    (hf : MMP.Flips.IsContraction k sX sY f) : IsDominant f := by
  have := hf.isProper
  have := hf.isIso_app
  refine ⟨dense_iff_inter_open.mpr fun V hV hVne => ?_⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let V' : X.Opens := ⟨V, hV⟩
  have hbot : f ⁻¹ᵁ V' = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
    intro y hy
    exact (Set.eq_empty_iff_forall_notMem.mp hempty) (f y) ⟨hy, y, rfl⟩
  have hsub : Subsingleton Γ(Y, f ⁻¹ᵁ V') := by
    rw [hbot]
    infer_instance
  have : Subsingleton Γ(X, V') :=
    (ConcreteCategory.bijective_of_isIso (f.app V')).1.subsingleton
  obtain ⟨x, hx⟩ := hVne
  have h10 := congrArg (X.presheaf.germ V' x hx).hom (Subsingleton.elim (1 : Γ(X, V')) 0)
  rw [map_one, map_zero] at h10
  exact one_ne_zero h10

end ContractedCurves

section FlipNumerics

variable {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {f : X ⟶ Z}
  [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]

private theorem exists_isRIntersectionNumber_aux' {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    rw [hDeq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  exact ⟨m, r, L, _, isRIntersectionNumber_sum_mul_degreeOn D r L hL hD' C⟩

private theorem numEquiv_add_smul_aux {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsNumericallyTrivialOver ℂ sX f N) (c : ℝ) :
    IsNumericallyEquivalentOver ℂ sX f (D + c • N) D := by
  refine ⟨hD.add (hN.1.smul c), hD, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨m₃, r₃, L₃, x₃, h₃⟩ := exists_isRIntersectionNumber_aux' hN.1 C
  have h0 := hN.eq_zero_of_isRIntersectionNumber hC h₃
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D N r₂ L₂ r₃ L₃ x₂ x₃ 1 c h₂ h₃
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum, h0]
  ring

/-- **`ρ = 1`.** If `ρ(X/Z) = 1` and `E` is an `ℝ`-Cartier divisor which is not numerically
`f`-trivial, then every `ℝ`-Cartier divisor differs from a real multiple of `E` by a numerically
`f`-trivial one. -/
private theorem exists_isNumericallyTrivialOver_sub_smul_aux
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) {D E : RDivisor X}
    (hD : IsCartierCombination D) (hE : IsCartierCombination E)
    (hE0 : ¬ IsNumericallyTrivialOver ℂ sX f E) :
    ∃ c : ℝ, IsNumericallyTrivialOver ℂ sX f (D - c • E) := by
  classical
  obtain ⟨m, a, L, hL, hDL⟩ := id hD
  obtain ⟨n, b, M, hM, hEM⟩ := id hE
  simp_rw [← MMP.Flips.toRDivisor_eq_mapCoeffs] at hDL hEM
  choose AD hAD using fun j =>
    exists_intersectionNumber_ofCartier_eq_degreeOn (sX := sX) (L j) (hL j)
  choose AE hAE using fun i =>
    exists_intersectionNumber_ofCartier_eq_degreeOn (sX := sX) (M i) (hM i)
  set δD : KCartierDivisor ℝ X := ∑ j, a j • KCartierDivisor.ofCartier ℝ (AD j) with hδDdef
  set δE : KCartierDivisor ℝ X := ∑ i, b i • KCartierDivisor.ofCartier ℝ (AE i) with hδEdef
  have hδD : ∀ C : ProperCurve sX, (C.cycle ℝ).intersectionNumber δD =
      ∑ j, a j * ((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℝ) := by
    intro C
    simp only [hδDdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hAD j C
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hδE : ∀ C : ProperCurve sX, (C.cycle ℝ).intersectionNumber δE =
      ∑ i, b i * ((M i).degreeOn ℂ sX C.ι C.dim_le (hM i) : ℝ) := by
    intro C
    simp only [hδEdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hAE i C
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hIRD := fun C : ProperCurve sX => isRIntersectionNumber_sum_mul_degreeOn D a L hL hDL C
  have hIRE := fun C : ProperCurve sX => isRIntersectionNumber_sum_mul_degreeOn E b M hM hEM C
  have hz := isRIntersectionNumber_zero (sX := sX)
  obtain ⟨C₀, hC₀, hpos⟩ : ∃ C : ProperCurve sX, C.IsContractedBy f ∧
      ∑ i, b i * ((M i).degreeOn ℂ sX C.ι C.dim_le (hM i) : ℝ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hE0 ⟨hE, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
    intro C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
    rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 E r₁ L₁ b M x₁ _ h₁ (hIRE C),
      (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 0 r₂ L₂ _ _ x₂ 0 h₂ (hz C)]
    exact hcon C hC
  have hfin : Module.finrank ℝ (RelativeNumericalDivisorClasses sX f) = 1 :=
    Module.finrank_eq_of_rank_eq (by rw [Cardinal.toENat_eq_one.mp hρ]; exact Nat.cast_one.symm)
  have hne : (Submodule.Quotient.mk δE : RelativeNumericalDivisorClasses sX f) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors]
    exact fun h => hpos (by rw [← hδE C₀]; exact h C₀ hC₀)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hfin (Submodule.Quotient.mk δD)
  have hmem : δD - c • δE ∈ relativeNumericallyTrivialDivisors sX f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  have hmem' := (mem_relativeNumericallyTrivialDivisors sX f).mp hmem
  have hDE : D - c • E = D + (-c) • E := by rw [neg_smul, sub_eq_add_neg]
  have hcc : IsCartierCombination (D - c • E) := by
    rw [hDE]
    exact hD.add (hE.smul _)
  refine ⟨c, hcc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
  intro C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
  have hlin := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D E a L b M _ _ 1 (-c)
    (hIRD C) (hIRE C)
  have hDE' : (1 : ℝ) • D + (-c) • E = D - c • E := by rw [one_smul, hDE]
  rw [hDE'] at hlin
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hlin,
    (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 0 r₂ L₂ _ _ x₂ 0 h₂ (hz C)]
  have h0 := hmem' C hC
  have e₁ := hδD C
  have e₂ := hδE C
  simp only [OneCycle.intersectionNumber, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h0 e₁ e₂
  rw [e₁, e₂] at h0
  linarith

/-- **Negativity on one contracted curve suffices when `ρ = 1`.** If `ρ(X/Z) = 1`, `M` is
`f`-anti-ample and an `ℝ`-Cartier divisor `G` has negative degree on one contracted curve, then `G`
is `f`-anti-ample. -/
private theorem isRelativelyAntiAmple_of_intNum_neg
    {sZ : Z ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Z] [IsNormal Z]
    (hXn : IsNormalVariety ℂ sX) (hZn : IsNormalVariety ℂ sZ) [IsProper f] (hfs : f ≫ sZ = sX)
    (hproj : IsProjective f) (hρ : MMP.Flips.relativePicardNumber sX f = 1)
    {M : RDivisor X} (hM : IsRelativelyAntiAmple f M) {G : RDivisor X}
    (hG : IsCartierCombination G) (Γ : ProperCurve sX) (hΓ : Γ.IsContractedBy f) {x : ℝ}
    (hx : HasIntersectionNumber sX G Γ x) (hneg : x < 0) : IsRelativelyAntiAmple f G := by
  have hA : IsRelativelyAmple f (-M) := hM
  have hAc : IsCartierCombination (-M) := hA.isCartierCombination
  obtain ⟨xA, hxA⟩ := hAc.exists_hasIntersectionNumber Γ
  have hxApos : 0 < xA := hA.pos_of_hasIntersectionNumber hXn hZn f hfs Γ hΓ hxA
  have hE0 : ¬ IsNumericallyTrivialOver ℂ sX f (-M) := by
    intro ht
    obtain ⟨m, r, L, hy⟩ := hxA
    have := ht.eq_zero_of_isRIntersectionNumber hΓ hy
    linarith
  obtain ⟨c, hc⟩ := exists_isNumericallyTrivialOver_sub_smul_aux hρ hG hAc hE0
  obtain ⟨m3, r3, L3, y, hy⟩ := exists_isRIntersectionNumber_aux' hc.1 Γ
  have hy0 := hc.eq_zero_of_isRIntersectionNumber hΓ hy
  have hlin := hx.smul_add_smul hxA 1 (-c)
  have e1 : (1 : ℝ) • G + (-c) • -M = G - c • -M := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  rw [e1] at hlin
  have hy' : HasIntersectionNumber sX (G - c • -M) Γ y := ⟨_, _, _, hy⟩
  have hxy := hlin.unique hy'
  have hcneg : c < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h hxApos.le]
  have hamp1 := hA.smul (neg_pos.2 hcneg)
  have hD1 : IsCartierCombination ((-c) • -M) := hAc.smul _
  have hne := numEquiv_add_smul_aux (f := f) hD1 hc (-1)
  have hamp2 := (MMP.Flips.relativelyAmple_basics sX sZ hXn hZn f hfs).2.2.2.2.2 hproj _ _ hne
    hamp1
  have e2 : -G = (-c) • -M + (-1 : ℝ) • (G - c • -M) := by module
  show IsRelativelyAmple f (-G)
  rw [e2]
  exact hamp2

/-- If an effective divisor has negative degree on a curve, so has one of its components. -/
private theorem exists_component_neg (hQ : MMP.Fourfold.IsQFactorial sX) {D : RDivisor X}
    (hD : 0 ≤ D) {Γ : ProperCurve sX} {x : ℝ} (hx : HasIntersectionNumber sX D Γ x)
    (hneg : x < 0) : ∃ P : Mori.PrimeDivisor X, P ∈ D.support ∧
      ∃ y, HasIntersectionNumber sX (Finsupp.single P (1 : ℝ)) Γ y ∧ y < 0 := by
  classical
  choose y hy using fun P : Mori.PrimeDivisor X =>
    (hQ.isCartierCombination (Finsupp.single P (1 : ℝ))).exists_hasIntersectionNumber Γ
  have hsum := hasIntersectionNumber_sum D.support (fun P => D P)
    (fun P => Finsupp.single P (1 : ℝ)) y (fun P _ => hy P)
  have hD' : ∑ P ∈ D.support, D P • (Finsupp.single P (1 : ℝ) : RDivisor X) = D := by
    conv_rhs => rw [← Finsupp.sum_single D]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hD'] at hsum
  have hxe := hx.unique hsum
  by_contra hcon
  push Not at hcon
  have : 0 ≤ ∑ P ∈ D.support, D P * y P := Finset.sum_nonneg fun P hP =>
    mul_nonneg (hD P) (hcon P hP (y P) (hy P))
  linarith

end FlipNumerics

section FlatDivisor

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]

/-- The boundary `Δ - ε (⌊Δ⌋ - T)`. -/
private noncomputable abbrev flatDiv (Δ : RDivisor X) (T : MMP.Mori.PrimeDivisor X) (ε : ℝ) :
    RDivisor X :=
  Δ - ε • (Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ) - Finsupp.single T (1 : ℝ))

private theorem flatDiv_apply (Δ : RDivisor X) (T : MMP.Mori.PrimeDivisor X) (ε : ℝ)
    (P : MMP.Mori.PrimeDivisor X) :
    flatDiv Δ T ε P = Δ P - ε * ((⌊Δ P⌋ : ℝ) - (Finsupp.single T (1 : ℝ) : RDivisor X) P) := by
  have h0 : (DivisorWithCoeffs.roundDown Δ) P = ⌊Δ P⌋ := DivisorWithCoeffs.coeff_roundDown Δ P
  have h1 : (Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)) P = (⌊Δ P⌋ : ℝ) := by
    have := Divisor.coeff_toRDivisor (DivisorWithCoeffs.roundDown Δ) P
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
    rw [this, h0]
  simp only [flatDiv, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, h1,
    smul_eq_mul]

private theorem floor_eq_of_bd {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ((⌊a⌋ : ℝ) = 1 ∧ a = 1) ∨ ((⌊a⌋ : ℝ) = 0 ∧ a < 1) := by
  by_cases h : a = 1
  · left; subst h; simp
  · right
    have hl : a < 1 := lt_of_le_of_ne h1 h
    exact ⟨by rw [Int.floor_eq_zero_iff.2 ⟨h0, hl⟩]; simp, hl⟩

private theorem flatDiv_props {Δ : RDivisor X} (hΔ : ∀ P, 0 ≤ Δ P ∧ Δ P ≤ 1)
    {T : MMP.Mori.PrimeDivisor X} (hT : Δ T = 1) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    0 ≤ flatDiv Δ T ε ∧ flatDiv Δ T ε ≤ Δ ∧
      DivisorWithCoeffs.roundDown (flatDiv Δ T ε) = Finsupp.single T 1 := by
  classical
  have key : ∀ P, 0 ≤ flatDiv Δ T ε P ∧ flatDiv Δ T ε P ≤ Δ P ∧
      (P = T → flatDiv Δ T ε P = 1) ∧ (P ≠ T → flatDiv Δ T ε P < 1) := by
    intro P
    rw [flatDiv_apply]
    have hb := hΔ P
    by_cases hPT : P = T
    · subst hPT
      have : (⌊Δ P⌋ : ℝ) = 1 := by rw [hT]; simp
      rw [Finsupp.single_eq_same, this, hT]
      simp
    · rw [Finsupp.single_eq_of_ne hPT]
      rcases floor_eq_of_bd hb.1 hb.2 with ⟨hf, hd⟩ | ⟨hf, hd⟩
      · rw [hf, hd]
        refine ⟨by linarith, by linarith, fun h => absurd h hPT, fun _ => by linarith⟩
      · rw [hf]
        refine ⟨by linarith, by linarith, fun h => absurd h hPT, fun _ => by linarith⟩
  refine ⟨fun P => (key P).1, fun P => (key P).2.1, ?_⟩
  ext P
  rw [DivisorWithCoeffs.coeff_roundDown]
  by_cases hPT : P = T
  · subst hPT
    rw [DivisorWithCoeffs.coeff_apply, (key P).2.2.1 rfl]
    simp [DivisorWithCoeffs.coeff_apply]
  · have h2 := (key P).2.2.2 hPT
    have h3 := (key P).1
    rw [DivisorWithCoeffs.coeff_apply, Int.floor_eq_zero_iff.2 ⟨h3, h2⟩]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hPT]

end FlatDivisor

section IsoNearTransport

/-- The coefficient of the pull-back of a Cartier divisor along an open immersion. -/
private theorem coeff_isPullback_of_isOpenImmersion {A B : Scheme.{0}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    (h : A ⟶ B) [IsOpenImmersion h] [IsDominant h] {D : Divisor B} (hD : D.IsCartier)
    {hB : ∀ Z : irreducibleComponents A, h (componentGenericPoint A Z) ∉ D.supp}
    {D' : Divisor A} (hp : D.IsPullback h hB D') (E : MMP.Mori.PrimeDivisor A)
    (F : MMP.Mori.PrimeDivisor B) (hEF : h E.genericPoint = F.genericPoint) :
    D'.coeff E = D.coeff F := by
  obtain ⟨V, hV, φ, hφ⟩ := hD (h E.genericPoint)
  rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hp hφ E hV
    (MMP.Mori.pointComponent (h E.genericPoint)),
    MMP.Positivity.ord_functionFieldMap_of_isIso h E F hEF]
  have hFV : F.genericPoint ∈ V := by rw [← hEF]; exact hV
  rw [hφ F ((F.genericPoint_mem_iff V).mp hFV), MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  have hZ : F.component = MMP.Mori.pointComponent (h E.genericPoint) := Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := B)) _ _
  rw [hZ]

/-- The coefficient of an `ℝ`-Cartier pull-back along an open immersion. -/
private theorem coeff_isRCartierPullback_of_isOpenImmersion {A B : Scheme.{0}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    (h : A ⟶ B) [IsOpenImmersion h] [IsDominant h] {D : RDivisor B} {D' : RDivisor A}
    (hp : IsRCartierPullback h D D') (E : MMP.Mori.PrimeDivisor A)
    (F : MMP.Mori.PrimeDivisor B) (hEF : h E.genericPoint = F.genericPoint) :
    D'.coeff E = D.coeff F := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hD'⟩ := hp
  choose hB hpb using hpb
  rw [hD', hD]
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := coeff_isPullback_of_isOpenImmersion h (hL j) (hpb j) E F hEF
  have e1 : (Divisor.toRDivisor (L' j)) E = (((L' j).coeff E : ℤ) : ℝ) :=
    Divisor.coeff_toRDivisor (L' j) E
  have e2 : (Divisor.toRDivisor (L j)) F = (((L j).coeff F : ℤ) : ℝ) :=
    Divisor.coeff_toRDivisor (L j) F
  rw [e1, e2, h1]

/-- An open immersion preserves the coheight of points. -/
private theorem coheight_of_isOpenImmersion' {A B : Scheme.{0}} (f : A ⟶ B) [IsOpenImmersion f]
    (x : A) : Order.coheight (f x) = Order.coheight x := by
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- Under an open immersion, a prime divisor goes to a prime divisor with the image generic
point. -/
private theorem exists_primeDivisor_genericPoint_eq' {A B : Scheme.{0}} (f : A ⟶ B)
    [IsOpenImmersion f] (P : MMP.Mori.PrimeDivisor A) :
    ∃ Q : MMP.Mori.PrimeDivisor B, f P.genericPoint = Q.genericPoint := by
  have hco : Order.coheight (f P.genericPoint) = 1 := by
    rw [coheight_of_isOpenImmersion' f, P.coheight_genericPoint]
  exact ⟨PrimeDivisor.ofCoheightOne _ hco, (PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm⟩

/-- The coefficient of the transform of a divisor under an isomorphism `f` at `Q` is the
coefficient at `P` with `f η_P = η_Q`. -/
private theorem transformDivisor_iso_apply' {A B : Scheme.{0}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (P : MMP.Mori.PrimeDivisor A) (Q : MMP.Mori.PrimeDivisor B)
    (hPQ : f P.genericPoint = Q.genericPoint) :
    MMP.Mori.RationalMap.transformDivisor f.toRationalMap T Q = T P :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f P Q).mpr hPQ)
    (fun E' hE' => by
      have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' Q).mp hE'
      exact PrimeDivisor.genericPoint_injective
        (f.isOpenEmbedding.injective (h.trans hPQ.symm))) _

/-- **A pull-back along the isomorphism of an isomorphism-near map is the restriction.** Let
`φ : X ⤏ Y` be a rational map such that every prime divisor of `Y` is the transform of at most one
prime divisor of `X`, defined on an open `O` and restricting there to an isomorphism onto an
open `O'`. If `N` is an `ℝ`-Cartier pull-back to `O` of `φ_* D` along `O ≅ O' ⊆ Y`, then `N` is
the restriction `D|_O`. -/
private theorem eq_restrictOpen_of_isRCartierPullback_iso
    {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [Y.IsSeparated]
    {φ : X.RationalMap Y}
    (hφ : ∀ Q : MMP.Mori.PrimeDivisor Y,
      {P : MMP.Mori.PrimeDivisor X |
        MMP.Mori.RationalMap.transformPrimeDivisor φ P = some Q}.Subsingleton)
    {O : X.Opens} {O' : Y.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    [IsIntegral O.toScheme] [IsLocallyNoetherian O.toScheme] [IsNormal O.toScheme]
    [IsIntegral O'.toScheme] [IsLocallyNoetherian O'.toScheme] [IsNormal O'.toScheme]
    {D : RDivisor X} {N : RDivisor O.toScheme}
    (hN : IsRCartierPullback (ι.hom ≫ O'.ι) (MMP.Mori.RationalMap.transformDivisor φ D) N) :
    N = D.restrictOpen O := by
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Y ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsDominant (ι.hom ≫ O'.ι) := by
    haveI : IsDominant ι.hom := inferInstance
    exact inferInstance
  refine Finsupp.ext fun P => ?_
  obtain ⟨Q', hQ'⟩ : ∃ Q' : MMP.Mori.PrimeDivisor O'.toScheme,
      ι.hom P.genericPoint = Q'.genericPoint := exists_primeDivisor_genericPoint_eq' ι.hom P
  have h1 := coeff_isRCartierPullback_of_isOpenImmersion (ι.hom ≫ O'.ι) hN P
    (OpenWeilRestriction.primeDivisorMap O'.ι Q') (by
      rw [Scheme.Hom.comp_apply, hQ']
      exact (OpenWeilRestriction.genericPoint_primeDivisorMap O'.ι Q').symm)
  have h2 := MMP.Mori.RationalMap.restrictOpen_transformDivisor_of_restrict_eq_iso hφ ι hι D
  have h3 := DFunLike.congr_fun h2 Q'
  rw [transformDivisor_iso_apply' ι.hom _ P Q' hQ'] at h3
  have e1 : (DivisorWithCoeffs.restrictOpen O' (MMP.Mori.RationalMap.transformDivisor φ D)) Q' =
      (MMP.Mori.RationalMap.transformDivisor φ D).coeff
        (OpenWeilRestriction.primeDivisorMap O'.ι Q') :=
    DivisorWithCoeffs.coeff_restrictOpen O' _ Q'
  have h4 : N P = ((MMP.Mori.RationalMap.transformDivisor φ D).coeff
      (OpenWeilRestriction.primeDivisorMap O'.ι Q')) := h1
  rw [h4]
  exact e1.symm.trans h3

end IsoNearTransport

section Construction

open MMP.Fourfold

/-- A `ℚ`-factorial variety `X`, projective over `U`, with canonical divisor `K`, a dlt pair
`(X, A + B)` with `A ≥ 0` big over `U` and `B ≥ 0` such that `𝐁₊(A/U)` contains no non-klt centre
of `(X, A + B)`, a divisor `C₀ ≥ 0` and a real `c > 0` with `K + A + B + c C₀` nef over `U`, and
`K + A + B ∼_{ℝ,U} D + α C₀` for some `D ≥ 0` with `Supp D ⊆ Supp ⌊A + B⌋`. -/
private structure St {U : Scheme.{0}} (sU : U ⟶ Spec (.of ℂ)) (n : ℕ) (α : ℝ) where
  X : Scheme.{0}
  sX : X ⟶ Spec (.of ℂ)
  [isIntegral : IsIntegral X]
  [isLocallyNoetherian : IsLocallyNoetherian X]
  [isNormal : IsNormal X]
  [compactSpace : CompactSpace X]
  [locallyOfFiniteType : LocallyOfFiniteType sX]
  π : X ⟶ U
  K : Divisor X
  A : RDivisor X
  B : RDivisor X
  C0 : RDivisor X
  D : RDivisor X
  c : ℝ
  hπU : π ≫ sU = sX
  hπ : IsGrothendieckProjective π
  hQ : MMP.Fourfold.IsQFactorial sX
  hK : K.IsCanonicalDivisor sX n
  hdlt : IsDivisoriallyLogTerminal sX (A + B)
  hA : 0 ≤ A
  hAbig : A.IsBigOver π
  hB : 0 ≤ B
  hcentre : ∀ Z : Set X, IsNonKltCentre sX (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X)
  hC0 : 0 ≤ C0
  hc : 0 < c
  hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + c • C0)
  hD : 0 ≤ D
  hDS : D.support ⊆ (DivisorWithCoeffs.roundDown (A + B)).support
  hα : 0 ≤ α
  hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) (D + α • C0)
  hUp : Mori.IsProjectiveVariety ℂ sU
  hUn : Mori.IsNormalVariety ℂ sU
  hA_n : ExistenceOfPlFlips n

attribute [local instance] St.isIntegral St.isLocallyNoetherian St.isNormal St.compactSpace
  St.locallyOfFiniteType

variable {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {n : ℕ} {α : ℝ}

/-- The properties of the step `s ⤏ s'` (when `K + Δ` is not nef). -/
private structure LinkProps (s s' : St sU n α)
    (R : Set (RelativeNumericalCurveClasses s.sX s.π)) {Z : Scheme.{0}}
    (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (f : s.X ⟶ Z) (fp : s'.X ⟶ Z)
    (φ : s.X.RationalMap s'.X) : Prop where
  step : IsMMPStep s.sX sU sZ s'.sX s.π n s.K (s.A + s.B) R f πZ fp φ
  fp_comp : fp ≫ πZ = s'.π
  ΔY_eq : s'.A + s'.B = Mori.RationalMap.transformDivisor φ (s.A + s.B)
  CY_eq : s'.C0 = Mori.RationalMap.transformDivisor φ s.C0
  D_eq : s'.D = Mori.RationalMap.transformDivisor φ s.D
  isGLB : IsGLB {t : ℝ | 0 ≤ t ∧ IsRelativelyNef ℂ s.sX s.π
    (Divisor.toRDivisor s.K + (s.A + s.B) + t • s.C0)} s'.c
  intersection_eq_zero :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor s.X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor s.K + (s.A + s.B) + s'.c • s.C0 = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree s.sX s.π (L j).divisorialSheaf u) = 0
  notIsoNear : ¬ Mori.RationalMap.IsIsoNear φ
    ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X)
  exc : ∀ Q : Mori.PrimeDivisor s.X, Mori.RationalMap.transformPrimeDivisor φ Q = none →
    s.D Q ≠ 0

/-- A step `s ⤏ s'`. When `K + Δ` is nef it is a dummy. -/
private structure Link (s s' : St sU n α) where
  R : Set (RelativeNumericalCurveClasses s.sX s.π)
  Z : Scheme.{0}
  sZ : Z ⟶ Spec (.of ℂ)
  πZ : Z ⟶ U
  f : s.X ⟶ Z
  fp : s'.X ⟶ Z
  φ : s.X.RationalMap s'.X
  props : ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B)) →
    LinkProps s s' R sZ πZ f fp φ

/-- The output of the geometric analysis of one step of the program. -/
private structure StepData (s : St sU n α) where
  l : ℝ
  R : Set (RelativeNumericalCurveClasses s.sX s.π)
  Z : Scheme.{0}
  sZ : Z ⟶ Spec (.of ℂ)
  πZ : Z ⟶ U
  f : s.X ⟶ Z
  Y : Scheme.{0}
  sY : Y ⟶ Spec (.of ℂ)
  [isLocallyNoetherian : IsLocallyNoetherian Y]
  [isNormal : IsNormal Y]
  [compactSpace : CompactSpace Y]
  fp : Y ⟶ Z
  φ : s.X.RationalMap Y
  step : IsMMPStep s.sX sU sZ sY s.π n s.K (s.A + s.B) R f πZ fp φ
  hl0 : 0 < l
  hnef_l : IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B) + (l * s.c) • s.C0)
  hnot_l : ∀ t : ℝ, 0 ≤ t → t < l * s.c →
    ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B) + t • s.C0)
  hzero : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor s.X) (hL : ∀ j, (L j).IsCartier),
    Divisor.toRDivisor s.K + (s.A + s.B) + (l * s.c) • s.C0 = ∑ j, r j • Divisor.toRDivisor (L j) ∧
      ∀ u ∈ R,
        ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree s.sX s.π (L j).divisorialSheaf u) = 0
  notIsoNear : ¬ Mori.RationalMap.IsIsoNear φ
    ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X)
  exc : ∀ Q : Mori.PrimeDivisor s.X, Mori.RationalMap.transformPrimeDivisor φ Q = none →
    s.D Q ≠ 0

attribute [local instance] StepData.isLocallyNoetherian StepData.isNormal StepData.compactSpace

/-- From the analysis of one step, the next model of the program. -/
private theorem link_of_stepData (s : St sU n α) (d : StepData s) :
    ∃ s' : St sU n α, Nonempty (Link s s') := by
  classical
  have hYn : IsNormalVariety ℂ d.sY := d.step.isNormalVariety
  haveI : IsIntegral d.Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType d.sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact d.sY := hYn.1.toQuasiCompact
  have hc := d.step.isContractionOfExtremalRay
  have hπYs : (d.fp ≫ d.πZ) ≫ sU = d.sY := by
    rw [Category.assoc, hc.comp_eq_target, d.step.comp_eq]
  have hbc := d.step.isBirationalContractionOver
  have hklt := s.hdlt.isKawamataLogTerminal_sub_smul_roundDown s.hQ s.hK one_pos le_rfl
  have hQ' : MMP.Fourfold.IsQFactorial d.sY := d.step.isQFactorial_target hklt
  have hdimY : topologicalKrullDim d.Y = n := topologicalKrullDim_target_step d.step hQ'
  obtain ⟨KY, hKY⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety d.sY hYn hdimY
  have hK' : Divisor.IsCanonicalDivisor d.sY n
      (Mori.RationalMap.transformDivisor d.φ s.K) :=
    isCanonicalDivisor_transformDivisor_step' d.step hQ' hKY s.hK
  have hunique := IsMMPStep.existsUnique_transformPrimeDivisor_eq_some d.step
  have hsm : ∀ (a : ℝ) (D' : RDivisor s.X), Mori.RationalMap.transformDivisor d.φ (a • D') =
      a • Mori.RationalMap.transformDivisor d.φ D' := fun a D' =>
    (Mori.RationalMap.transformDivisorₗ ℝ d.φ).map_smul a D'
  haveI := s.hUp
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  refine ⟨{
    X := d.Y
    sX := d.sY
    π := d.fp ≫ d.πZ
    K := Mori.RationalMap.transformDivisor d.φ s.K
    A := Mori.RationalMap.transformDivisor d.φ s.A
    B := Mori.RationalMap.transformDivisor d.φ s.B
    C0 := Mori.RationalMap.transformDivisor d.φ s.C0
    D := Mori.RationalMap.transformDivisor d.φ s.D
    c := d.l * s.c
    hπU := hπYs
    hπ := hbc.isGrothendieckProjective_target
    hQ := hQ'
    hK := hK'
    hdlt := ?_
    hA := Mori.RationalMap.transformDivisor_nonneg d.φ s.hA
    hAbig := isBigOver_transformDivisor_step d.step s.hAbig
    hB := Mori.RationalMap.transformDivisor_nonneg d.φ s.hB
    hcentre := ?_
    hC0 := Mori.RationalMap.transformDivisor_nonneg d.φ s.hC0
    hc := mul_pos d.hl0 s.hc
    hnef := ?_
    hD := Mori.RationalMap.transformDivisor_nonneg d.φ s.hD
    hDS := ?_
    hα := s.hα
    hlin := ?_
    hUp := s.hUp
    hUn := s.hUn
    hA_n := s.hA_n : St sU n α }, ⟨?_⟩⟩
  · have h := d.step.isDivisoriallyLogTerminal_transformDivisor s.hdlt
    rwa [map_add] at h
  · intro W hW
    rw [← map_add] at hW
    exact d.step.not_subset_augmentedBaseLocusOver s.hAbig s.hcentre hW
  · have h := d.step.isCartierCombination_and_isRelativelyNef_add_smul s.hdlt d.hnef_l d.hzero hK'
    have e : Mori.RationalMap.transformDivisor d.φ s.A + Mori.RationalMap.transformDivisor d.φ s.B =
        Mori.RationalMap.transformDivisor d.φ (s.A + s.B) := (map_add _ _ _).symm
    rw [e]
    exact h.2
  · rw [← map_add, ← transformDivisor_roundDown_aux' d.φ hunique]
    exact support_transformDivisor_subset d.φ hunique s.hDS
  · have h := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver sU
      hc.isNormalVariety_source hYn s.hπU hπYs hbc s.hlin
    have e1 : Mori.RationalMap.transformDivisor d.φ (Divisor.toRDivisor s.K + (s.A + s.B)) =
        Divisor.toRDivisor (Mori.RationalMap.transformDivisor d.φ s.K) +
          (Mori.RationalMap.transformDivisor d.φ s.A +
            Mori.RationalMap.transformDivisor d.φ s.B) := by
      rw [map_add, map_add, transformDivisor_toRDivisor_aux']
    have e2 : Mori.RationalMap.transformDivisor d.φ (s.D + α • s.C0) =
        Mori.RationalMap.transformDivisor d.φ s.D + α • Mori.RationalMap.transformDivisor d.φ s.C0 :=
      by rw [map_add, hsm]
    rw [e1, e2] at h
    exact h
  · have hglb : IsGLB {t : ℝ | 0 ≤ t ∧ IsRelativelyNef ℂ s.sX s.π
        (Divisor.toRDivisor s.K + (s.A + s.B) + t • s.C0)} (d.l * s.c) :=
      IsLeast.isGLB ⟨⟨(mul_pos d.hl0 s.hc).le, d.hnef_l⟩,
        fun t ht => not_lt.1 fun h => d.hnot_l t ht.1 h ht.2⟩
    exact Link.mk d.R d.Z d.sZ d.πZ d.f d.fp d.φ
      (fun _ => LinkProps.mk d.step rfl (map_add _ _ _).symm rfl rfl hglb d.hzero d.notIsoNear
        d.exc)

/-- The extremal ray and its contraction at a non-nef model, with the scaling threshold
`λ c`. -/
private structure RayData (s : St sU n α) where
  l : ℝ
  R : Set (RelativeNumericalCurveClasses s.sX s.π)
  Z : Scheme.{0}
  sZ : Z ⟶ Spec (.of ℂ)
  πZ : Z ⟶ U
  f : s.X ⟶ Z
  hc : IsContractionOfExtremalRay ℂ s.sX sU sZ s.π R f πZ
  hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor s.X) (hL : ∀ j, (L j).IsCartier),
    Divisor.toRDivisor s.K + (s.A + s.B) = ∑ j, r j • Divisor.toRDivisor (L j) ∧
      ∀ u ∈ R, u ≠ 0 →
        ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree s.sX s.π (L j).divisorialSheaf u) < 0
  hl0 : 0 < l
  hnef_l : IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B) + (l * s.c) • s.C0)
  hnot_l : ∀ t : ℝ, 0 ≤ t → t < l * s.c →
    ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B) + t • s.C0)
  hzero : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor s.X) (hL : ∀ j, (L j).IsCartier),
    Divisor.toRDivisor s.K + (s.A + s.B) + (l * s.c) • s.C0 = ∑ j, r j • Divisor.toRDivisor (L j) ∧
      ∀ u ∈ R,
        ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree s.sX s.π (L j).divisorialSheaf u) = 0
  kind : IsMoriFibreSpace s.sX sZ n s.K (s.A + s.B) f ∨
    IsDivisorialContractionOfPair s.sX sZ n s.K (s.A + s.B) f ∨
    IsFlippingContraction s.sX sZ n s.K (s.A + s.B) f

/-- If `K + A + B` is not nef over `U`, there is a `(K + A + B)`-negative extremal ray with its
contraction, at the scaling threshold `λ c` of `C₀`. -/
private theorem rayData_exists (s : St sU n α)
    (hnef : ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B))) :
    Nonempty (RayData s) := by
  haveI := s.hUp
  haveI : IsNormal U := s.hUn.2
  have hXp : Mori.IsProjectiveVariety ℂ s.sX :=
    Mori.IsProjectiveVariety.of_isProjective s.hUp s.hπ s.hπU
  obtain ⟨l, R, Z, sZ, f, πZ, hc, hneg, hl0, hl1, hnefl, hzero, hnot', hkind⟩ :=
    IsDivisoriallyLogTerminal.exists_isContractionOfExtremalRay_isRelativelyNef_add_smul hXp
      s.hUp s.hπU s.hQ s.hK s.hdlt s.hA s.hAbig s.hB s.hcentre hnef s.hnef
  refine ⟨⟨l, R, Z, sZ, πZ, f, hc, hneg, hl0, ?_, ?_, ?_, hkind⟩⟩
  · rw [smul_smul] at hnefl
    exact hnefl
  · intro t ht0 htl
    have h := hnot' (t / s.c) (div_nonneg ht0 s.hc.le) (by
      rw [div_lt_iff₀ s.hc]; linarith)
    rw [smul_smul, div_mul_cancel₀ _ s.hc.ne'] at h
    exact h
  · obtain ⟨m, r, L, hL, he, hv⟩ := hzero
    rw [smul_smul] at he
    exact ⟨m, r, L, hL, he, hv⟩

/-- The degree on the class of a contracted curve is the degree along the curve. -/
private theorem degree_relativeClass_eq_degreeOn {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ U}
    (M : Divisor X) (hM : M.IsCartier) (C : ProperCurve sX) (hC : C.IsContractedBy π) :
    haveI := hM.isInvertibleModule_divisorialSheaf
    RelativeNumericalCurveClasses.degree sX π M.divisorialSheaf (C.relativeClass π hC) =
      (M.degreeOn ℂ sX C.ι C.dim_le hM : ℝ) := by
  haveI := hM.isInvertibleModule_divisorialSheaf
  exact OneCycle.degree_cycle ℝ _ C

/-- An `f`-ample Cartier divisor has positive degree on every proper curve contracted by `f`. -/
private theorem degreeOn_pos_of_isRelativelyAmpleCartier' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (f : X ⟶ Z) {D : Divisor X} (hD : IsRelativelyAmpleCartier f D)
    (hDc : D.IsCartier) (C : ProperCurve sX) (hC : C.IsContractedBy f) :
    0 < D.degreeOn ℂ sX C.ι C.dim_le hDc := by
  obtain ⟨hD', hamp⟩ := hD
  haveI := hD'.isInvertibleModule_divisorialSheaf
  have hrel : MMP.Mori.IsRelativelyAmple f D.divisorialSheaf := fun y => by
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
    exact ⟨V, hV, hyV, hamp V hV⟩
  exact MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy f _ hrel C hC

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors. -/
private theorem exists_presentation {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D : RDivisor X} (h : IsCartierCombination D) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X), (∀ j, (L j).IsCartier) ∧
      D = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  exact ⟨m, r, L, hL, by simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hD⟩

/-- **Numerics on a contracted curve.** If `-(K + Δ)` is `f`-ample, then `D · Γ < 0` for every
proper curve `Γ` contracted by `f`: indeed `(K + Δ) · Γ < 0`, `(K + Δ + λ c C₀) · Γ = 0` since
`[Γ] ∈ R`, so `C₀ · Γ > 0`, and `K + Δ ≡_U D + α C₀`. -/
private theorem exists_neg_of_contracted (s : St sU n α) (r : RayData s)
    (hanti : IsRelativelyAntiAmple r.f (Divisor.toRDivisor s.K + (s.A + s.B)))
    (Γ : ProperCurve s.sX) (hΓ : Γ.IsContractedBy r.f) :
    ∃ (m : ℕ) (ρ : Fin m → ℝ) (L : Fin m → Divisor s.X) (x : ℝ),
      IsRIntersectionNumber ℂ s.sX s.D ρ L Γ x ∧ x < 0 := by
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  haveI : QuasiCompact s.sX := hXn.1.toQuasiCompact
  have hΓπ : Γ.IsContractedBy s.π := by
    intro x hx
    rw [← r.hc.comp_eq]
    exact congrArg r.πZ (hΓ x hx)
  have hwd := IsRIntersectionNumber.eq_and_linear ℂ s.sX Γ
  obtain ⟨m₁, ρ₁, L₁, hm₁, hρ₁, hL₁, hKΔ⟩ := hanti
  have hL₁c : ∀ j, (L₁ j).IsCartier := fun j => (hL₁ j).1
  have hKΔeq : Divisor.toRDivisor s.K + (s.A + s.B) =
      ∑ j, (-ρ₁ j) • Divisor.toRDivisor (L₁ j) := by
    rw [← neg_neg (Divisor.toRDivisor s.K + (s.A + s.B)), hKΔ]
    simp [neg_smul, Finset.sum_neg_distrib]
  have hxK := isRIntersectionNumber_sum_mul_degreeOn (k := ℂ) (sX := s.sX) _ (fun j => -ρ₁ j) L₁
    hL₁c hKΔeq Γ
  have hxKneg : (∑ j, (-ρ₁ j) * ((L₁ j).degreeOn ℂ s.sX Γ.ι Γ.dim_le (hL₁c j) : ℝ)) < 0 := by
    have : 0 < ∑ j, ρ₁ j * ((L₁ j).degreeOn ℂ s.sX Γ.ι Γ.dim_le (hL₁c j) : ℝ) :=
      Finset.sum_pos (fun j _ => mul_pos (hρ₁ j)
        (by exact_mod_cast degreeOn_pos_of_isRelativelyAmpleCartier' r.f (hL₁ j) (hL₁c j) Γ hΓ))
        ⟨⟨0, hm₁⟩, Finset.mem_univ _⟩
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith
  obtain ⟨m₂, ρ₂, L₂, hL₂, he₂, hv₂⟩ := r.hzero
  have hu : Γ.relativeClass s.π hΓπ ∈ r.R := (r.hc.isContractedBy_iff Γ hΓπ).mp hΓ
  have hx₂ : IsRIntersectionNumber ℂ s.sX
      (Divisor.toRDivisor s.K + (s.A + s.B) + (r.l * s.c) • s.C0) ρ₂ L₂ Γ 0 := by
    have h := isRIntersectionNumber_sum_mul_degreeOn (k := ℂ) (sX := s.sX) _ ρ₂ L₂ hL₂ he₂ Γ
    have e : ∑ j, ρ₂ j * ((L₂ j).degreeOn ℂ s.sX Γ.ι Γ.dim_le (hL₂ j) : ℝ) = 0 := by
      rw [← hv₂ _ hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [degree_relativeClass_eq_degreeOn (L₂ j) (hL₂ j) Γ hΓπ]
    rwa [e] at h
  obtain ⟨m₃, ρ₃, L₃, hL₃, he₃⟩ := exists_presentation (s.hQ.isCartierCombination s.C0)
  obtain ⟨y, hy⟩ := Helpers_lem_bnv_negative_perturbation.exists_isRIntersectionNumber'
    (k := ℂ) (sX := s.sX) ρ₃ L₃ hL₃ he₃ Γ
  have hsum := hwd.2 (Divisor.toRDivisor s.K + (s.A + s.B)) s.C0 (fun j => -ρ₁ j) L₁ ρ₃ L₃ _ y
    1 (r.l * s.c) hxK hy
  rw [one_smul] at hsum
  have hxy := hwd.1 _ _ _ _ _ _ _ hsum hx₂
  have hlc : 0 < r.l * s.c := mul_pos r.hl0 s.hc
  have hypos : 0 < y := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨m₄, ρ₄, L₄, hL₄, he₄⟩ := exists_presentation (s.hQ.isCartierCombination s.D)
  obtain ⟨xD, hxD⟩ := Helpers_lem_bnv_negative_perturbation.exists_isRIntersectionNumber'
    (k := ℂ) (sX := s.sX) ρ₄ L₄ hL₄ he₄ Γ
  have hsum2 := hwd.2 s.D s.C0 ρ₄ L₄ ρ₃ L₃ xD y 1 α hxD hy
  rw [one_smul] at hsum2
  have hsum3 := hwd.2 (Divisor.toRDivisor s.K + (s.A + s.B)) (s.D + α • s.C0)
    (fun j => -ρ₁ j) L₁ _ _ _ _ 1 (-1) hxK hsum2
  have hN : Divisor.toRDivisor s.K + (s.A + s.B) - (s.D + α • s.C0) =
      (1 : ℝ) • (Divisor.toRDivisor s.K + (s.A + s.B)) + (-1 : ℝ) • (s.D + α • s.C0) := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [← hN] at hsum3
  have hw := s.hlin.isWeilNumericallyEquivalentOver (k := ℂ) (sX := s.sX)
  have h0 : IsRIntersectionNumber ℂ s.sX (0 : RDivisor s.X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor s.X) Γ 0 :=
    isRIntersectionNumber_zero Γ
  have hfin := hw.2.2 Γ hΓπ _ _ _ _ _ _ _ _ hsum3 h0
  exact ⟨m₄, ρ₄, L₄, xD, hxD, by nlinarith [mul_nonneg s.hα hypos.le]⟩

/-- Every proper curve contracted by `f` lies in `Supp D`. -/
private theorem point_mem_supp_of_contracted (s : St sU n α) (r : RayData s)
    (hanti : IsRelativelyAntiAmple r.f (Divisor.toRDivisor s.K + (s.A + s.B)))
    (Γ : ProperCurve s.sX) (hΓ : Γ.IsContractedBy r.f) : Γ.point ∈ s.D.supp := by
  by_contra hnot
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  haveI : QuasiCompact s.sX := hXn.1.toQuasiCompact
  obtain ⟨m, ρ, L, x, hx, hneg⟩ := exists_neg_of_contracted s r hanti Γ hΓ
  have := IsRIntersectionNumber.nonneg_of_isEffective ℂ s.sX hXn s.D
    (s.hQ.isCartierCombination s.D) (DivisorWithCoeffs.isEffective_iff_nonneg.2 s.hD) Γ hnot ρ L hx
  linarith

/-- **The contraction is birational.** Since `K + Δ ∼_{ℝ,U} D + α C₀`, `C₀ · R > 0` and
`(K + Δ) · R < 0`, one has `D · z < 0` on `R`, so every curve contracted by `f` lies in
`Supp D`; if `dim Z < dim X`, every closed point of `X` lies on a contracted curve, so
`X ⊆ Supp D`, absurd. -/
private theorem not_isMoriFibreSpace (s : St sU n α) (r : RayData s) :
    ¬ IsMoriFibreSpace s.sX r.sZ n s.K (s.A + s.B) r.f := by
  intro h
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  have hanti : IsRelativelyAntiAmple r.f (Divisor.toRDivisor s.K + (s.A + s.B)) :=
    h.isRelativelyAmple
  haveI : IsProper r.f := h.isContraction.isProper
  haveI : IsDominant r.f := isDominant_of_isContraction h.isContraction
  haveI : JacobsonSpace s.X := LocallyOfFiniteType.jacobsonSpace s.sX
  obtain ⟨w, hwD, hwc⟩ : ((s.D.supp : Set s.X)ᶜ ∩ closedPoints s.X).Nonempty :=
    nonempty_inter_closedPoints ⟨genericPoint s.X, genericPoint_notMem_supp s.D⟩
      s.D.supp.isClosed.isOpen_compl.isLocallyClosed
  have hwcl : IsClosed ({w} : Set s.X) := mem_closedPoints_iff.mp hwc
  obtain ⟨C, hCc, hCw⟩ := exists_properCurve_isContractedBy_through_of_dim_lt
    (sZ := r.sZ) (sX := s.sX) hXn.1 hZn.1 r.f h.isContraction.comp_eq h.dim_lt hwcl
  exact hwD (hCw.mem_closed s.D.supp.isClosed (point_mem_supp_of_contracted s r hanti C hCc))

/-- In the divisorial case, the exceptional divisor `E` of `f` is an `f`-exceptional prime divisor
which is a component of `D`, and the only prime divisor of `X` without transform. -/
private theorem divisorial_data (s : St sU n α) (r : RayData s)
    (h : IsDivisorialContractionOfPair s.sX r.sZ n s.K (s.A + s.B) r.f) :
    ∃ E : MMP.Mori.PrimeDivisor s.X, MMP.Flips.exceptionalSet r.f = E.support ∧ s.D E ≠ 0 ∧
      ∀ Q : MMP.Mori.PrimeDivisor s.X,
        Mori.RationalMap.transformPrimeDivisor (Scheme.Hom.toRationalMap r.f) Q = none → Q = E := by
  classical
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  have hanti : IsRelativelyAntiAmple r.f (Divisor.toRDivisor s.K + (s.A + s.B)) :=
    h.isRelativelyAntiAmple
  haveI : IsProper r.f := h.isBirationalContraction.isProper
  have hbir : IsBirationalMorphism r.f := h.isBirationalContraction.surjective_and_isBirational.2
  haveI : IsIntegral r.Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType r.sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian r.Z := LocallyOfFiniteType.isLocallyNoetherian r.sZ
  haveI : IsNormal r.Z := hZn.2
  have hW : IsNormalVariety ℂ (r.f ≫ r.sZ) := by
    rw [h.isBirationalContraction.comp_eq]; exact hXn
  obtain ⟨E, hE⟩ := h.exists_exceptionalSet_eq
  have hexc : IsExceptionalPrimeDivisor r.sZ r.f E := by
    refine ⟨hW, hbir, inferInstance, ?_⟩
    refine (MMP.Flips.ProperDivisorOver.support_subset_exceptionalSet_iff hZn
      (ProperDivisorOver.mk ⟨s.X, r.f, hW, hbir, E⟩ inferInstance)).1 ?_
    show (E.support : Set s.X) ⊆ MMP.Flips.exceptionalSet r.f
    rw [hE]
  have hcoef : s.D E ≠ 0 :=
    coeff_ne_zero_of_isExceptionalPrimeDivisor_of_curves hZn.1 h.isBirationalContraction.comp_eq
      (F := s.D) (fun C hC => point_mem_supp_of_contracted s r hanti C hC) hexc
  refine ⟨E, hE, hcoef, fun Q hQ => ?_⟩
  have hQexc : IsExceptionalPrimeDivisor r.sZ r.f Q := by
    by_contra hnot
    obtain ⟨P, -, -, htr⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hZn r.f hW hbir Q hnot
    have := htr (Finsupp.single Q (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single, hQ] at this
    simp at this
  obtain ⟨hY', hf', hp', hQexc'⟩ := hQexc
  have hsub := (MMP.Flips.ProperDivisorOver.support_subset_exceptionalSet_iff hZn
    (ProperDivisorOver.mk ⟨s.X, r.f, hW, hbir, Q⟩ inferInstance)).2 hQexc'
  have hgen : Q.genericPoint ∈ Q.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hQE : Q.genericPoint ∈ E.support := by
    rw [← hE]; exact hsub hgen
  exact (MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E Q hQE).symm

/-- In the divisorial case, every prime divisor contracted by `f` is a component of `D`: it is
covered by curves contracted by `f`, on which `D` is negative. -/
private theorem divisorial_exc (s : St sU n α) (r : RayData s)
    (h : IsDivisorialContractionOfPair s.sX r.sZ n s.K (s.A + s.B) r.f) :
    ∀ Q : Mori.PrimeDivisor s.X,
      Mori.RationalMap.transformPrimeDivisor (Scheme.Hom.toRationalMap r.f) Q = none →
        s.D Q ≠ 0 := by
  obtain ⟨E, -, hE, hQ⟩ := divisorial_data s r h
  intro Q hQn
  rw [hQ Q hQn]
  exact hE

/-- In the divisorial case, `f` is not an isomorphism near `⌊Δ⌋`: its exceptional divisor `E` is a
component of `D`, hence of `⌊Δ⌋`, and `f_* E = 0`. -/
private theorem divisorial_notIsoNear (s : St sU n α) (r : RayData s)
    (h : IsDivisorialContractionOfPair s.sX r.sZ n s.K (s.A + s.B) r.f) :
    ¬ Mori.RationalMap.IsIsoNear (Scheme.Hom.toRationalMap r.f)
      ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X) := by
  intro hiso
  obtain ⟨E, hEx, hE, -⟩ := divisorial_data s r h
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  haveI : (r.Z).IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from r.sZ]
    haveI := hZn.1.toIsSeparated
    infer_instance⟩
  obtain ⟨O, hSO, hO⟩ := exists_isOpenImmersion_of_isIsoNear r.f hiso
  have hgen : E.genericPoint ∈ E.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hmem : E.genericPoint ∈ ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X) := by
    refine DivisorWithCoeffs.mem_supp_iff.2 ⟨E, ?_, hgen⟩
    exact Finsupp.mem_support_iff.1 (s.hDS (Finsupp.mem_support_iff.2 hE))
  have hex : E.genericPoint ∈ MMP.Flips.exceptionalSet r.f := by
    rw [hEx]; exact hgen
  exact hex ⟨O, hSO hmem, hO⟩

/-- **The divisorial case.** `E = Ex(f)` is a prime divisor covered by contracted curves, so it is
a component of `D` and of `⌊Δ⌋`; `φ = f` contracts it (`φ_* E = 0`), so it is not an isomorphism
near `⌊Δ⌋`, and the primes contracted by `φ` are components of `D`. -/
private theorem stepData_of_divisorial (s : St sU n α) (r : RayData s)
    (h : IsDivisorialContractionOfPair s.sX r.sZ n s.K (s.A + s.B) r.f) :
    Nonempty (StepData s) := by
  classical
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  haveI : IsIntegral r.Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType r.sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian r.Z := LocallyOfFiniteType.isLocallyNoetherian r.sZ
  haveI : IsNormal r.Z := hZn.2
  haveI : QuasiCompact r.sZ := hZn.1.toQuasiCompact
  haveI : CompactSpace r.Z := QuasiCompact.compactSpace_of_compactSpace r.sZ
  have hXp : Mori.IsProjectiveVariety ℂ s.sX :=
    Mori.IsProjectiveVariety.of_isProjective s.hUp s.hπ s.hπU
  have hbir : Mori.RationalMap.IsBirational (Scheme.Hom.toRationalMap r.f) :=
    h.isBirationalContraction.surjective_and_isBirational.2
  have hstep : IsMMPStep s.sX sU r.sZ r.sZ s.π n s.K (s.A + s.B) r.R r.f r.πZ (𝟙 r.Z)
      (Scheme.Hom.toRationalMap r.f) := by
    refine ⟨hXp, s.hUp, s.hdlt.isLogCanonical s.hK (s.hQ.isCartierCombination _), s.hQ, r.hneg,
      r.hc, hZn, Category.id_comp _, ?_, Or.inl ⟨h, inferInstance, hbir, ?_⟩⟩
    · exact Stacks.FiniteMorphismProjective.isProjective_of_isFinite (𝟙 r.Z)
    · unfold MMP.Flips.RationalMap.IsOver
      rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
      simp
  exact ⟨StepData.mk r.l r.R r.Z r.sZ r.πZ r.f r.Z r.sZ (𝟙 r.Z) (Scheme.Hom.toRationalMap r.f)
    hstep r.hl0 r.hnef_l r.hnot_l r.hzero (divisorial_notIsoNear s r h) (divisorial_exc s r h)⟩

/-- **A flip of the flipping contraction exists.** A component `T` of `⌊Δ⌋` has `-T` `f`-ample, and
with `Δ♭ = Δ - ε(⌊Δ⌋ - T)` for small `ε`, `f` is a pl-flipping contraction of the plt pair
`(X, Δ♭)`; `ExistenceOfPlFlips n` gives a pl-flip, which is a flip of `(X, Δ)` by
`Flips.IsFlip.isFlipOfPair`. -/
private theorem exists_flip (s : St sU n α) (r : RayData s)
    (h : IsFlippingContraction s.sX r.sZ n s.K (s.A + s.B) r.f) :
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (fp : Y ⟶ r.Z) (φ : s.X.RationalMap Y)
      (hfl : IsFlipOfPair s.sX r.sZ sY n s.K (s.A + s.B) r.f fp φ),
      IsGrothendieckProjective fp := by
  classical
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  haveI : QuasiCompact s.sX := hXn.1.toQuasiCompact
  haveI : IsIntegral r.Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType r.sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian r.Z := LocallyOfFiniteType.isLocallyNoetherian r.sZ
  haveI : IsNormal r.Z := hZn.2
  have hfs : r.f ≫ r.sZ = s.sX := h.isSmall.comp_eq
  haveI : IsProper r.f := h.isSmall.toIsContraction.isProper
  have hρ := h.relativePicardNumber_eq_one
  have hanti := h.isRelativelyAntiAmple
  have hproj : IsProjective r.f := h.isGrothendieckProjective
  have hXp : Mori.IsProjectiveVariety ℂ s.sX :=
    Mori.IsProjectiveVariety.of_isProjective s.hUp s.hπ s.hπU
  have hZp : Mori.IsProjectiveVariety ℂ r.sZ :=
    Mori.IsProjectiveVariety.of_isProjective s.hUp r.hc.isGrothendieckProjective_target
      r.hc.comp_eq_target
  -- a contracted curve on which `D` is negative, and a component `T` of `D` negative on it
  obtain ⟨Γ₀, hΓ₀⟩ := exists_properCurve_isContractedBy_of_relativePicardNumber_eq_one _ hρ
  obtain ⟨m, ρ, L, xD, hxD, hxDneg⟩ := exists_neg_of_contracted s r hanti Γ₀ hΓ₀
  obtain ⟨T, hTD, yT, hyT, hyTneg⟩ := exists_component_neg s.hQ s.hD ⟨m, ρ, L, hxD⟩ hxDneg
  have hTS : T ∈ (DivisorWithCoeffs.roundDown (s.A + s.B)).support := s.hDS hTD
  have hbd : ∀ P : Mori.PrimeDivisor s.X, 0 ≤ (s.A + s.B) P ∧ (s.A + s.B) P ≤ 1 :=
    fun P => s.hdlt.isBoundary P
  have hT1 : (s.A + s.B) T = 1 := by
    rw [Finsupp.mem_support_iff] at hTS
    have h0 : (DivisorWithCoeffs.roundDown (s.A + s.B)) T = ⌊(s.A + s.B) T⌋ :=
      DivisorWithCoeffs.coeff_roundDown (s.A + s.B) T
    rcases floor_eq_of_bd (hbd T).1 (hbd T).2 with ⟨-, hd⟩ | ⟨hf, -⟩
    · exact hd
    · exfalso
      apply hTS
      rw [h0]
      exact_mod_cast hf
  -- the numerics: `-T` and `-(K + Δ♭)` are `f`-ample
  have hanti_T : IsRelativelyAntiAmple r.f (Finsupp.single T (1 : ℝ) : RDivisor s.X) :=
    isRelativelyAntiAmple_of_intNum_neg hXn hZn hfs hproj hρ hanti
      (s.hQ.isCartierCombination _) Γ₀ hΓ₀ hyT hyTneg
  obtain ⟨xM, hxM⟩ := (s.hQ.isCartierCombination
    (Divisor.toRDivisor s.K + (s.A + s.B))).exists_hasIntersectionNumber Γ₀
  have hxMneg : xM < 0 := hanti.neg_of_hasIntersectionNumber hXn hZn r.f hfs Γ₀ hΓ₀ hxM
  obtain ⟨yS, hyS⟩ := (s.hQ.isCartierCombination
    (Divisor.toRDivisor (DivisorWithCoeffs.roundDown (s.A + s.B)) -
      Finsupp.single T (1 : ℝ))).exists_hasIntersectionNumber Γ₀
  obtain ⟨ε, hε0, hε1, hεx⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 * xM + (-ε) * yS < 0 := by
    refine ⟨min (1 / 2) (-xM / (2 * (|yS| + 1))), lt_min (by norm_num)
      (div_pos (by linarith) (by positivity)), (min_le_left _ _).trans (by norm_num), ?_⟩
    set ε := min (1 / 2) (-xM / (2 * (|yS| + 1))) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have h2 : ε ≤ -xM / (2 * (|yS| + 1)) := min_le_right _ _
    have h3 : ε * (2 * (|yS| + 1)) ≤ -xM := (le_div_iff₀ (by positivity)).1 h2
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self yS) hε0.le
    have h5 := mul_le_mul_of_nonneg_left (neg_le_abs yS) hε0.le
    nlinarith
  have hGeq : Divisor.toRDivisor s.K + flatDiv (s.A + s.B) T ε =
      (1 : ℝ) • (Divisor.toRDivisor s.K + (s.A + s.B)) +
        (-ε) • (Divisor.toRDivisor (DivisorWithCoeffs.roundDown (s.A + s.B)) -
          Finsupp.single T (1 : ℝ)) := by
    simp only [flatDiv]
    module
  have hGx := hxM.smul_add_smul hyS 1 (-ε)
  rw [← hGeq] at hGx
  have hantib : IsRelativelyAntiAmple r.f (Divisor.toRDivisor s.K + flatDiv (s.A + s.B) T ε) :=
    isRelativelyAntiAmple_of_intNum_neg hXn hZn hfs hproj hρ hanti
      (s.hQ.isCartierCombination _) Γ₀ hΓ₀ hGx hεx
  -- the plt pair `(X, Δ♭)`
  obtain ⟨hb0, hble, hround⟩ := flatDiv_props hbd hT1 hε0 hε1
  have hdltb := IsDivisoriallyLogTerminal.of_le s.hdlt hb0 hble s.hK
    (s.hQ.isCartierCombination (Divisor.toRDivisor s.K + flatDiv (s.A + s.B) T ε))
  have hplt := IsDivisoriallyLogTerminal.isPurelyLogTerminal_of_roundDown_eq_single hdltb hround
  have hsingle : Divisor.toRDivisor (Finsupp.single T (1 : ℤ) : Divisor s.X) =
      Finsupp.single T (1 : ℝ) := by
    rw [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
    simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
  have hpl : IsPlFlippingContraction s.sX r.sZ (flatDiv (s.A + s.B) T ε) r.f :=
    { isPurelyLogTerminal := hplt
      isNormalVariety_target := hZn
      isGrothendieckProjective := h.isGrothendieckProjective
      isQFactorial := s.hQ
      isSmall := h.isSmall
      relativePicardNumber_eq_one := hρ
      exists_isRelativelyAntiAmple := ⟨n, s.K, s.hK, hantib⟩
      exists_reducedPart_eq_single := ⟨T, hround⟩
      isRelativelyAntiAmple_reducedPart := by
        show IsRelativelyAntiAmple r.f (Divisor.toRDivisor (DivisorWithCoeffs.roundDown _))
        rw [hround, hsingle]
        exact hanti_T }
  obtain ⟨X', hX'l, hX'n, hX'c, sX', fp, g, hpf⟩ := s.hA_n s.X s.sX s.hK.topologicalKrullDim_eq
    r.Z r.sZ hZp _ r.f hpl
  obtain ⟨n', K', hK'can, hflip⟩ := hpf.exists_isFlip
  have hn' : n' = n := by
    have h1 := hK'can.topologicalKrullDim_eq
    have h2 := s.hK.topologicalKrullDim_eq
    rw [h1] at h2
    exact_mod_cast h2
  subst hn'
  obtain ⟨ψ0, hψ0⟩ :=
    MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor _ hXn hK'can s.hK
  have hK'eq : K' = s.K + principalDivisor ψ0 := by rw [← hψ0]; abel
  have hflip' : MMP.Flips.IsFlip ℂ s.sX r.sZ sX'
      (Divisor.toRDivisor s.K + (Divisor.toRDivisor (principalDivisor ψ0) +
        flatDiv (s.A + s.B) T ε)) r.f fp g := by
    have e : Divisor.toRDivisor s.K + (Divisor.toRDivisor (principalDivisor ψ0) +
        flatDiv (s.A + s.B) T ε) = Divisor.toRDivisor K' + flatDiv (s.A + s.B) T ε := by
      rw [hK'eq, map_add]; abel
    rw [e]
    exact hflip
  have hΔ₀ := s.hdlt.isKawamataLogTerminal_sub_smul_roundDown s.hQ s.hK one_pos le_rfl
  have hπset : IsProjectiveSetting ℂ s.sX r.sZ r.f := ⟨inferInstance, inferInstance, hXp, hZp, hfs⟩
  exact ⟨X', sX', hX'l, hX'n, hX'c, fp, g,
    hflip'.isFlipOfPair hπset s.hQ h.isGrothendieckProjective hρ h.isLogCanonical hΔ₀ hanti
      hpf.isGrothendieckProjective, hpf.isGrothendieckProjective⟩

/-- A flip step does not contract any prime divisor, so `exc` holds vacuously. -/
private theorem flip_exc (s : St sU n α) (r : RayData s)
    (h : IsFlippingContraction s.sX r.sZ n s.K (s.A + s.B) r.f)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {fp : Y ⟶ r.Z} {φ : s.X.RationalMap Y}
    (hstep : IsMMPStep s.sX sU r.sZ sY s.π n s.K (s.A + s.B) r.R r.f r.πZ fp φ)
    (hfl : IsFlipOfPair s.sX r.sZ sY n s.K (s.A + s.B) r.f fp φ) :
    ∀ Q : Mori.PrimeDivisor s.X, Mori.RationalMap.transformPrimeDivisor φ Q = none →
      s.D Q ≠ 0 := by
  classical
  intro Q hQ
  exfalso
  have hf := hfl.isFlip.isSmall_source
  have hfp := hfl.isFlip.isSmall
  have hg := hfl.isFlip.isModificationOf
  have hXv : AlgebraicGeometry.IsVariety ℂ s.sX := hf.isVariety_source
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hfp.isVariety_source
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : s.X.IsSeparated := isSeparated_of_isVariety' hXv
  haveI : Y.IsSeparated := isSeparated_of_isVariety' hYv
  obtain ⟨V, Vp, hV, hVp, ι, ⟨p, hp, hVle, hιp⟩, -⟩ :=
    MMP.Flips.IsModificationOf.exists_iso_of_isSmall hf hfp hg
  have hVd : Dense ((V.compl : TopologicalSpace.Opens s.X) : Set s.X) :=
    V.compl.2.dense (nonempty_compl_of_two_le' hV)
  have hVpd : Dense ((Vp.compl : TopologicalSpace.Opens Y) : Set Y) :=
    Vp.compl.2.dense (nonempty_compl_of_two_le' hVp)
  let e' : s.X.PartialIso Y := ⟨V.compl, hVd, Vp.compl, hVpd, ι⟩
  have he' : e'.toRationalMap = φ := by
    rw [← hp, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨V.compl, hVd, le_rfl, hVle, ?_⟩
    have h0 : s.X.homOfLE (le_refl V.compl) = 𝟙 _ := by
      rw [← cancel_mono (Scheme.Opens.ι V.compl)]
      simp
    change s.X.homOfLE (le_refl V.compl) ≫ ι.hom ≫ Scheme.Opens.ι Vp.compl =
      s.X.homOfLE hVle ≫ p.hom
    rw [hιp, h0, Category.id_comp]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Scheme.RationalMap Y s.X, ψ = e'.symm.toRationalMap := ⟨_, rfl⟩
  have hinv : Mori.RationalMap.IsInverse φ ψ := ⟨e', he', hψdef.symm⟩
  have A1 := Mori.RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hinv
    (O := V.compl) (O' := Vp.compl) (by rwa [TopologicalSpace.Closeds.compl_compl]) ι
    ⟨p, hp, hVle, hιp⟩ (Finsupp.single Q (1 : ℕ) : DivisorWithCoeffs ℕ s.X)
  rw [Mori.RationalMap.transformDivisor_single_of_eq_none hQ, map_zero] at A1
  exact Finsupp.single_ne_zero.mpr one_ne_zero A1.symm

/-- An injective morphism to a separated `k`-scheme of finite type maps a proper curve onto a
proper curve, for the induced structure morphism. -/
private theorem isProperCurve_of_injective_aux'' {k : Type} [Field k] {W Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY] {sW : W ⟶ Spec (.of k)}
    (ι : W ⟶ Y) (hι : Function.Injective ι) (hs : ι ≫ sY = sW) (C : ProperCurve sW) :
    IsProperCurve sY (ι C.point) := by
  subst hs
  exact isProperCurve_of_injective_aux' sY ι hι C

/-- A flip step is not an isomorphism near `⌊Δ⌋`: a curve `Σ ⊆ Supp D ⊆ Supp ⌊Δ⌋` contracted by `f`
has `(K + Δ) · Σ < 0`, whereas `φ_*(K + Δ)` is `f⁺`-ample, so `Σ` is not mapped isomorphically to
a curve contracted by `f⁺`. -/
private theorem flip_notIsoNear (s : St sU n α) (r : RayData s)
    (h : IsFlippingContraction s.sX r.sZ n s.K (s.A + s.B) r.f)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {fp : Y ⟶ r.Z} {φ : s.X.RationalMap Y}
    (hstep : IsMMPStep s.sX sU r.sZ sY s.π n s.K (s.A + s.B) r.R r.f r.πZ fp φ)
    (hfl : IsFlipOfPair s.sX r.sZ sY n s.K (s.A + s.B) r.f fp φ) :
    ¬ Mori.RationalMap.IsIsoNear φ
      ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X) := by
  classical
  intro hiso
  obtain ⟨O, O', hSO, ι, g, hg, hO, hcomm⟩ := hiso
  have hXn : IsNormalVariety ℂ s.sX := r.hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ r.sZ := r.hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := hfl.isFlip.isNormalVariety_flip
  haveI : QuasiCompact s.sX := hXn.1.toQuasiCompact
  haveI : IsSeparated s.sX := hXn.1.toIsSeparated
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  haveI : IsSeparated sY := hYn.1.toIsSeparated
  haveI : IsIntegral r.Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType r.sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian r.Z := LocallyOfFiniteType.isLocallyNoetherian r.sZ
  haveI : IsNormal r.Z := hZn.2
  haveI : s.X.IsSeparated := isSeparated_of_isVariety' hXn.1
  haveI : Y.IsSeparated := isSeparated_of_isVariety' hYn.1
  haveI : r.Z.IsSeparated := isSeparated_of_isVariety' hZn.1
  have hfs : r.f ≫ r.sZ = s.sX := h.isSmall.comp_eq
  have hfps : fp ≫ r.sZ = sY := hfl.isFlip.isSmall.comp_eq
  haveI : IsProper r.f := h.isSmall.toIsContraction.isProper
  haveI : IsProper fp := hfl.isFlip.isProper
  have hρ := h.relativePicardNumber_eq_one
  have hanti := h.isRelativelyAntiAmple
  -- a contracted curve inside `⌊Δ⌋`
  obtain ⟨Γ, hΓ⟩ := exists_properCurve_isContractedBy_of_relativePicardNumber_eq_one _ hρ
  have hΓD : Γ.point ∈ s.D.supp := point_mem_supp_of_contracted s r hanti Γ hΓ
  have hΓS : Γ.point ∈ ((DivisorWithCoeffs.roundDown (s.A + s.B)).supp : Set s.X) := by
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hΓD
    refine DivisorWithCoeffs.mem_supp_iff.2 ⟨E, ?_, hxE⟩
    exact Finsupp.mem_support_iff.1 (s.hDS (Finsupp.mem_support_iff.2 hE))
  have hcl : closure ({Γ.point} : Set s.X) ⊆ O :=
    (closure_minimal (Set.singleton_subset_iff.2 hΓS)
      (DivisorWithCoeffs.roundDown (s.A + s.B)).supp.isClosed).trans hSO
  -- the opens `O ≅ O'`
  haveI : Nonempty O := ⟨⟨Γ.point, hSO hΓS⟩⟩
  haveI : Nonempty O' := ⟨ι.hom (Classical.arbitrary O)⟩
  have hOn : IsNormalVariety ℂ (O.ι ≫ s.sX) := hXn.restrictOpen O
  have hO'n : IsNormalVariety ℂ (O'.ι ≫ sY) := hYn.restrictOpen O'
  haveI : IsIntegral O.toScheme := hOn.1.toIsIntegral
  haveI : IsNormal O.toScheme := hOn.2
  haveI : LocallyOfFiniteType (O.ι ≫ s.sX) := hOn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian O.toScheme := LocallyOfFiniteType.isLocallyNoetherian (O.ι ≫ s.sX)
  haveI : QuasiCompact (O.ι ≫ s.sX) := hOn.1.toQuasiCompact
  haveI : CompactSpace O.toScheme := QuasiCompact.compactSpace_of_compactSpace (O.ι ≫ s.sX)
  haveI : IsIntegral O'.toScheme := hO'n.1.toIsIntegral
  haveI : IsNormal O'.toScheme := hO'n.2
  haveI : LocallyOfFiniteType (O'.ι ≫ sY) := hO'n.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian O'.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (O'.ι ≫ sY)
  haveI : IsDominant O.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O
  haveI : IsDominant O'.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O'
  haveI : IsDominant ι.hom := inferInstance
  haveI : IsOpenImmersion (ι.hom ≫ O'.ι) := inferInstance
  haveI : IsDominant (ι.hom ≫ O'.ι) := inferInstance
  -- the morphism `O → Y` commutes with the maps to `Z` and `Spec ℂ`
  have hcommZ : (ι.hom ≫ O'.ι) ≫ fp = O.ι ≫ r.f := by
    have hover : MMP.Flips.RationalMap.IsOver r.f fp φ := hfl.isFlip.isModificationOf.2
    have hrep : (g.compHom fp).toRationalMap = r.f.toRationalMap := by
      have h0 := hover
      unfold MMP.Flips.RationalMap.IsOver at h0
      rw [← hg, ← Scheme.RationalMap.compHom_toRationalMap] at h0
      exact h0
    obtain ⟨h1₀, h2₀⟩ := restrict_eq' r.f.toRationalMap (g.compHom fp) hrep
    obtain ⟨h1', h2'⟩ := restrict_eq' r.f.toRationalMap r.f.toPartialMap rfl
    have h1 : g.domain ≤ r.f.toRationalMap.toPartialMap.domain := h1₀
    have h2 : s.X.homOfLE h1 ≫ r.f.toRationalMap.toPartialMap.hom = g.hom ≫ fp := h2₀
    have e1 : s.X.homOfLE (hO.trans h1) ≫ r.f.toRationalMap.toPartialMap.hom =
        ι.hom ≫ O'.ι ≫ fp := by
      rw [← Scheme.homOfLE_homOfLE s.X hO h1, Category.assoc, h2]
      rw [← Category.assoc, hcomm, Category.assoc]
    have hOT : O ≤ (Scheme.Hom.toPartialMap r.f).domain := le_top
    have e2 : s.X.homOfLE (hOT.trans h1') ≫ r.f.toRationalMap.toPartialMap.hom = O.ι ≫ r.f := by
      rw [← Scheme.homOfLE_homOfLE s.X hOT h1', Category.assoc, h2']
      simp only [Scheme.Hom.toPartialMap]
      rw [← Scheme.homOfLE_ι s.X (le_top : O ≤ ⊤)]
      rfl
    rw [Category.assoc]
    exact e1.symm.trans e2
  have hg2s : (ι.hom ≫ O'.ι) ≫ sY = O.ι ≫ s.sX := by
    rw [← hfps, ← Category.assoc, hcommZ, Category.assoc, hfs]
  -- the divisors
  have hMc : IsCartierCombination (Divisor.toRDivisor s.K + (s.A + s.B)) :=
    s.hQ.isCartierCombination _
  have hpb1 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen O hMc
  have hM'c : IsCartierCombination (Mori.RationalMap.transformDivisor φ
      (Divisor.toRDivisor s.K + (s.A + s.B))) := hfl.isFlip.isCartierCombination_transform
  have hamp' : IsRelativelyAmple fp (Mori.RationalMap.transformDivisor φ
      (Divisor.toRDivisor s.K + (s.A + s.B))) := hfl.isFlip.isRelativelyAmple_transform
  obtain ⟨N₂, hpb2⟩ : ∃ N₂ : RDivisor O.toScheme, IsRCartierPullback (ι.hom ≫ O'.ι)
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor s.K + (s.A + s.B))) N₂ := by
    obtain ⟨m, r', L, hL, hDeq⟩ := hM'c
    choose L' hL' using fun j => (hL j).exists_isPullback
      (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant (ι.hom ≫ O'.ι) (L j))
    exact ⟨∑ j, r' j • Divisor.toRDivisor (L' j), m, r', L, L', hL,
      by simpa only [toRDivisor_eq_mapCoeffs] using hDeq, fun j => ⟨_, hL' j⟩, rfl⟩
  have hunique := IsMMPStep.existsUnique_transformPrimeDivisor_eq_some hstep
  have hφ : ∀ Q : Mori.PrimeDivisor Y,
      {P : Mori.PrimeDivisor s.X | Mori.RationalMap.transformPrimeDivisor φ P = some Q}.Subsingleton :=
    fun Q P hP P' hP' => (hunique Q).unique hP hP'
  have hN : N₂ = DivisorWithCoeffs.restrictOpen O (Divisor.toRDivisor s.K + (s.A + s.B)) :=
    eq_restrictOpen_of_isRCartierPullback_iso hφ ι ⟨g, hg, hO, hcomm⟩ hpb2
  -- the curves
  obtain ⟨CV, hCV⟩ := MMP.Threefold.Resolution.exists_properCurve_of_closure_subset ℂ O Γ hcl
  have hinj : Function.Injective (ι.hom ≫ O'.ι) := (ι.hom ≫ O'.ι).isOpenEmbedding.injective
  have hΓ'p : IsProperCurve sY ((ι.hom ≫ O'.ι) CV.point) :=
    isProperCurve_of_injective_aux'' sY (ι.hom ≫ O'.ι) hinj hg2s CV
  let Γ' : ProperCurve sY := ⟨(ι.hom ≫ O'.ι) CV.point, hΓ'p⟩
  have hrCV₁ : Set.range (CV.ι ≫ O.ι) = closure {O.ι CV.point} := CV.range_comp O.ι rfl
  have hrCV₂ : Set.range (CV.ι ≫ (ι.hom ≫ O'.ι)) = closure {(ι.hom ≫ O'.ι) CV.point} :=
    CV.range_comp (ι.hom ≫ O'.ι) hg2s
  have hkey : ∀ w : CV.scheme, fp ((ι.hom ≫ O'.ι) (CV.ι w)) = r.f (O.ι (CV.ι w)) := fun w =>
    calc fp ((ι.hom ≫ O'.ι) (CV.ι w)) = ((ι.hom ≫ O'.ι) ≫ fp) (CV.ι w) :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = (O.ι ≫ r.f) (CV.ι w) := by rw [hcommZ]
      _ = r.f (O.ι (CV.ι w)) := Scheme.Hom.comp_apply _ _ _
  have hmemΓ : ∀ w : CV.scheme, O.ι (CV.ι w) ∈ closure ({Γ.point} : Set s.X) := fun w => by
    rw [← hCV, ← hrCV₁]
    exact ⟨w, Scheme.Hom.comp_apply _ _ _⟩
  have hval : ∀ x ∈ closure ({Γ'.point} : Set Y), fp x = r.f Γ.point := by
    intro x hx
    have hx' : x ∈ Set.range (CV.ι ≫ (ι.hom ≫ O'.ι)) := by rw [hrCV₂]; exact hx
    obtain ⟨z, rfl⟩ := hx'
    rw [Scheme.Hom.comp_apply, hkey z]
    exact hΓ _ (hmemΓ z)
  have hΓ'c : Γ'.IsContractedBy fp := fun x hx =>
    (hval x hx).trans (hval _ (subset_closure rfl)).symm
  -- the intersection numbers
  obtain ⟨x₁, hx₁⟩ := hMc.exists_hasIntersectionNumber Γ
  have hx₁neg : x₁ < 0 := hanti.neg_of_hasIntersectionNumber hXn hZn r.f hfs Γ hΓ hx₁
  obtain ⟨x₂, hx₂⟩ := hM'c.exists_hasIntersectionNumber Γ'
  have hx₂pos : 0 < x₂ := hamp'.pos_of_hasIntersectionNumber hYn hZn fp hfps Γ' hΓ'c hx₂
  have hI₁ := IsRCartierPullback.hasIntersectionNumber (g := O.ι) (sT := s.sX)
    (sW := O.ι ≫ s.sX) rfl hpb1 CV Γ hCV hx₁
  have hI₂ := IsRCartierPullback.hasIntersectionNumber (g := ι.hom ≫ O'.ι) (sT := sY)
    (sW := O.ι ≫ s.sX) hg2s hpb2 CV Γ' rfl hx₂
  rw [hN] at hI₂
  have hu := hI₁.unique hI₂
  rw [Helpers_thm_bqp_klt_compactification.residueFieldDegree_of_isOpenImmersion' O.ι,
    Helpers_thm_bqp_klt_compactification.residueFieldDegree_of_isOpenImmersion'
      (ι.hom ≫ O'.ι)] at hu
  simp only [Nat.cast_one, one_mul] at hu
  linarith

/-- **The flipping case.** A component `T` of `⌊Δ⌋` has `T · Σ < 0` on a contracted curve `Σ`; with
`Δ♭ = Δ - ε(⌊Δ⌋ - T)` the pair `(X, Δ♭)` is plt and `f` is a pl-flipping contraction, so
`ExistenceOfPlFlips n` gives a pl-flip, which is a flip of `(X, Δ)` by `Flips.IsFlip.isFlipOfPair`;
`φ` is not an isomorphism near `Σ ⊆ Supp ⌊Δ⌋` since the push-forward of `K + Δ` is `f⁺`-ample. -/
private theorem stepData_of_flipping (s : St sU n α) (r : RayData s)
    (h : IsFlippingContraction s.sX r.sZ n s.K (s.A + s.B) r.f) :
    Nonempty (StepData s) := by
  classical
  obtain ⟨Y, sY, hYl, hYn, hYc, fp, φ, hfl, hfp⟩ := exists_flip s r h
  have hYv : IsNormalVariety ℂ sY := hfl.isFlip.isNormalVariety_flip
  haveI : IsIntegral Y := hYv.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.1.toLocallyOfFiniteType
  have hXp : Mori.IsProjectiveVariety ℂ s.sX :=
    Mori.IsProjectiveVariety.of_isProjective s.hUp s.hπ s.hπU
  have hstep : IsMMPStep s.sX sU r.sZ sY s.π n s.K (s.A + s.B) r.R r.f r.πZ fp φ :=
    ⟨hXp, s.hUp, s.hdlt.isLogCanonical s.hK (s.hQ.isCartierCombination _), s.hQ, r.hneg, r.hc,
      hYv, hfl.isFlip.isSmall.comp_eq, hfp, Or.inr hfl⟩
  exact ⟨StepData.mk r.l r.R r.Z r.sZ r.πZ r.f Y sY fp φ hstep r.hl0 r.hnef_l r.hnot_l r.hzero
    (flip_notIsoNear s r h hstep hfl) (flip_exc s r h hstep hfl)⟩

/-- **The geometric analysis of one step.** When `K + Δ` is not nef over `U`,
`IsDivisoriallyLogTerminal.exists_isContractionOfExtremalRay_isRelativelyNef_add_smul` (with
`c • C₀` in place of `C`) gives `0 < λ ≤ 1`, a `(K + Δ)`-negative extremal ray `R` and its
contraction `f`, with `K + Δ + λ c C₀` nef and zero on `R`, and `K + Δ + t C₀` not nef for
`t < λ c`. Since `K + Δ ∼_{ℝ,U} D + α C₀` and `C₀ · R > 0`, `D · z < 0` on `R`, so every curve
contracted by `f` lies in `Supp D ⊆ Supp ⌊Δ⌋`. Hence `f` is not a Mori fibre space (every point
lies on a contracted curve), and it is either a divisorial contraction whose exceptional divisor is
a component of `D` (then `φ_* E = 0` so `φ` is not an isomorphism near `⌊Δ⌋`, and the contracted
primes lie in `Supp D`), or a small contraction, a flip of which exists by `ExistenceOfPlFlips n`
applied to the plt pair `(X, Δ - ε(⌊Δ⌋ - T))` for a component `T` of `⌊Δ⌋` with `T · Σ < 0` and
transfers to a flip of `(X, Δ)` by `Flips.IsFlip.isFlipOfPair`; in this case a contracted curve
`Σ ⊆ Supp ⌊Δ⌋` is not mapped isomorphically (the push-forward of `K + Δ` is `f⁺`-ample), so `φ` is
not an isomorphism near `⌊Δ⌋`. -/
private theorem stepData_exists (s : St sU n α)
    (hnef : ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B))) :
    Nonempty (StepData s) := by
  obtain ⟨r⟩ := rayData_exists s hnef
  rcases r.kind with h | h | h
  · exact absurd h (not_isMoriFibreSpace s r)
  · exact stepData_of_divisorial s r h
  · exact stepData_of_flipping s r h

/-- If `K + A + B` is not nef over `U`, a model `s` is linked to a next model `s'` by a
divisorial contraction of a component of `D` or by a flip. -/
private theorem step_exists_of_not_nef (s : St sU n α)
    (hnef : ¬ IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B))) :
    ∃ s' : St sU n α, Nonempty (Link s s') := by
  obtain ⟨d⟩ := stepData_exists s hnef
  exact link_of_stepData s d

/-- The one step lemma. -/
private theorem step_exists (s : St sU n α) : ∃ s' : St sU n α, Nonempty (Link s s') := by
  by_cases hnef : IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B))
  · exact ⟨s, ⟨Link.mk ∅ s.X s.sX s.π (𝟙 s.X) (𝟙 s.X) (Scheme.Hom.toRationalMap (𝟙 s.X))
      (fun h => absurd hnef h)⟩⟩
  · exact step_exists_of_not_nef s hnef

/-- Nefness of the adjoint divisor of a model. -/
private def Nef (s : St sU n α) : Prop :=
  IsRelativelyNef ℂ s.sX s.π (Divisor.toRDivisor s.K + (s.A + s.B))

private noncomputable def next (s : St sU n α) : St sU n α := Classical.choose (step_exists s)

private noncomputable def lk (s : St sU n α) : Link s (next s) :=
  Classical.choice (Classical.choose_spec (step_exists s))

private noncomputable def chain (s0 : St sU n α) : ℕ → St sU n α
  | 0 => s0
  | i + 1 => next (chain s0 i)

open Classical in
private noncomputable def stop (s0 : St sU n α) : ℕ∞ :=
  if h : ∃ i, Nef (chain s0 i) then (Nat.find h : ℕ∞) else ⊤

private theorem not_nef_of_lt (s0 : St sU n α) {i : ℕ} (hi : (i : ℕ∞) < stop s0) :
    ¬ Nef (chain s0 i) := by
  classical
  unfold stop at hi
  split_ifs at hi with h
  · exact Nat.find_min h (by exact_mod_cast hi)
  · exact fun hn => h ⟨i, hn⟩

private noncomputable abbrev lkAt (s0 : St sU n α) (i : ℕ) :
    Link (chain s0 i) (chain s0 (i + 1)) := lk (chain s0 i)

private noncomputable def rayAt (s0 : St sU n α) : ∀ i : ℕ,
    Set (RelativeNumericalCurveClasses
      (modelStr s0.sX (fun i => (chain s0 (i + 1)).sX) i)
      (modelMap s0.π (fun i => (chain s0 (i + 1)).π) i))
  | 0 => (lkAt s0 0).R
  | j + 1 => (lkAt s0 (j + 1)).R

private noncomputable def fAt (s0 : St sU n α) : ∀ i : ℕ,
    modelSeq s0.X (fun i => (chain s0 (i + 1)).X) i ⟶ (lkAt s0 i).Z
  | 0 => (lkAt s0 0).f
  | j + 1 => (lkAt s0 (j + 1)).f

private noncomputable def phiAt (s0 : St sU n α) : ∀ i : ℕ,
    (modelSeq s0.X (fun i => (chain s0 (i + 1)).X) i).RationalMap (chain s0 (i + 1)).X
  | 0 => (lkAt s0 0).φ
  | j + 1 => (lkAt s0 (j + 1)).φ

/-- The `MMPWithScaling` of `K + A + B` with scaling of `C₀` whose models are the successive
models `chain s0 i`. -/
private noncomputable def mkP (s0 : St sU n α) (hc1 : s0.c = 1)
    (hlc : IsLogCanonical s0.sX n s0.K (s0.A + s0.B + s0.C0)) :
    MMPWithScaling s0.sX sU s0.π n s0.K (s0.A + s0.B) s0.C0 where
  n := stop s0
  Y i := (chain s0 (i + 1)).X
  sY i := (chain s0 (i + 1)).sX
  isIntegral i := (chain s0 (i + 1)).isIntegral
  compactSpace i := (chain s0 (i + 1)).compactSpace
  isLocallyNoetherian i := (chain s0 (i + 1)).isLocallyNoetherian
  isNormal i := (chain s0 (i + 1)).isNormal
  locallyOfFiniteType i := by
    cases i with
    | zero => exact s0.locallyOfFiniteType
    | succ j => exact (chain s0 (j + 1)).locallyOfFiniteType
  πY i := (chain s0 (i + 1)).π
  KY i := (chain s0 (i + 1)).K
  ΔY i := (chain s0 (i + 1)).A + (chain s0 (i + 1)).B
  CY i := (chain s0 (i + 1)).C0
  threshold i := (chain s0 (i + 1)).c
  R := rayAt s0
  Z i := (lkAt s0 i).Z
  sZ i := (lkAt s0 i).sZ
  πZ i := (lkAt s0 i).πZ
  f := fAt s0
  fp i := (lkAt s0 i).fp
  φ := phiAt s0
  isLogCanonical := hlc
  isEffective_boundary := DivisorWithCoeffs.isEffective_iff_nonneg.2 (add_nonneg s0.hA s0.hB)
  isEffective_scaling := DivisorWithCoeffs.isEffective_iff_nonneg.2 s0.hC0
  isCartierCombination_scaling := s0.hQ.isCartierCombination _
  isRelativelyNef := by
    have := s0.hnef
    rw [hc1, one_smul] at this
    exact this
  isQFactorial i _ := by
    cases i with
    | zero => exact s0.hQ
    | succ j => exact (chain s0 (j + 1)).hQ
  comp_eq i _ := by
    cases i with
    | zero => exact s0.hπU
    | succ j => exact (chain s0 (j + 1)).hπU
  isGrothendieckProjective i _ := by
    cases i with
    | zero => exact s0.hπ
    | succ j => exact (chain s0 (j + 1)).hπ
  isCanonicalDivisor i _ := (chain s0 (i + 1)).hK
  ΔY_eq i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).ΔY_eq
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).ΔY_eq
  CY_eq i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).CY_eq
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).CY_eq
  isGLB_threshold i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).isGLB
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).isGLB
  not_isRelativelyNef i hi := by
    cases i with
    | zero => exact not_nef_of_lt s0 hi
    | succ j => exact not_nef_of_lt s0 hi
  isNegative i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).step.isNegative
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).step.isNegative
  intersection_eq_zero i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).intersection_eq_zero
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).intersection_eq_zero
  isContractionOfExtremalRay i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).step.isContractionOfExtremalRay
    | succ j =>
      exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).step.isContractionOfExtremalRay
  fp_comp_eq i hi := (((lkAt s0 i).props (not_nef_of_lt s0 hi)).fp_comp)
  divisorial_or_flip i hi := by
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 hi)).step.divisorial_or_flip
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 hi)).step.divisorial_or_flip

/-- Non-klt centres of a smaller boundary are non-klt centres of a larger one, on a
`ℚ`-factorial variety. -/
private theorem isNonKltCentre_of_le' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hQ : MMP.Fourfold.IsQFactorial sX) {Θ Θ' : RDivisor X} (hΘ' : IsLogPair sX Θ')
    (hle : Θ ≤ Θ') {Z : Set X} (hZ : IsNonKltCentre sX Θ Z) : IsNonKltCentre sX Θ' Z := by
  obtain ⟨hΘ, F, n', K', b, hF, hb, hb0⟩ := hZ
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨b', a', ha', rfl⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
      hΘ'.isNormalVariety ha.1 (hQ.isCartierCombination _) F
  have := MMP.Flips.IsDiscrepancy.le_of_le ha' ha hle
  exact ⟨hΘ', F, n', K', 1 + a', hF, ⟨a', ha', rfl⟩, by linarith⟩

/-- The initial state of the construction. -/
private noncomputable def initSt (hA_n : ExistenceOfPlFlips n) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hUn : Mori.IsNormalVariety ℂ sU) {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hXq : MMP.Fourfold.IsQFactorial sX) {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {A B C : RDivisor X} (hdlt : IsDivisoriallyLogTerminal sX (A + B + C))
    (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcentre : ∀ Z : Set X, IsNonKltCentre sX (A + B + C) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + C))
    {D : RDivisor X} (hD : 0 ≤ D)
    (hDS : D.support ⊆ (DivisorWithCoeffs.roundDown (A + B)).support) (hα : 0 ≤ α)
    (hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) (D + α • C)) :
    St sU n α where
  X := X
  sX := sX
  π := π
  K := K
  A := A
  B := B
  C0 := C
  D := D
  c := 1
  hπU := hπU
  hπ := hπ
  hQ := hXq
  hK := hK
  hdlt := IsDivisoriallyLogTerminal.of_le hdlt (add_nonneg hA hB) (le_add_of_nonneg_right hC) hK
    (hXq.isCartierCombination _)
  hA := hA
  hAbig := hAbig
  hB := hB
  hcentre := fun Z hZ => hcentre Z (isNonKltCentre_of_le' hXq hdlt.toIsLogPair
    (le_add_of_nonneg_right hC) hZ)
  hC0 := hC
  hc := one_pos
  hnef := by rw [one_smul]; exact hnef
  hD := hD
  hDS := hDS
  hα := hα
  hlin := hlin
  hUp := hUp
  hUn := hUn
  hA_n := hA_n

/-- The construction stops after finitely many steps (special termination). -/
private theorem stop_ne_top (hB_n : SpecialFiniteness n) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hUn : Mori.IsNormalVariety ℂ sU) (s0 : St sU n α) (hc1 : s0.c = 1)
    (hlc : IsLogCanonical s0.sX n s0.K (s0.A + s0.B + s0.C0))
    (hdlt : IsDivisoriallyLogTerminal s0.sX (s0.A + s0.B + s0.C0))
    (hAS : Disjoint s0.A.support (DivisorWithCoeffs.roundDown (s0.A + s0.B)).support)
    (hcentre : ∀ Z : Set s0.X, IsNonKltCentre s0.sX (s0.A + s0.B + s0.C0) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver s0.π s0.A : Set s0.X)) :
    stop s0 ≠ ⊤ := by
  intro htop
  classical
  let P := mkP s0 hc1 hlc
  have hP : P.n = ⊤ := htop
  have hlt : ∀ i : ℕ, (i : ℕ∞) < stop s0 := fun i => by rw [htop]; exact ENat.coe_lt_top i
  have hle : ∀ i : ℕ, (i : ℕ∞) ≤ P.n := fun i => by rw [hP]; exact le_top
  have hXn : topologicalKrullDim s0.X = n := s0.hK.topologicalKrullDim_eq
  have hAS' : ∀ E : Mori.PrimeDivisor s0.X, s0.A E ≠ 0 →
      DivisorWithCoeffs.roundDown (s0.A + s0.B) E = 0 := by
    intro E hE
    have := Finset.disjoint_left.1 hAS (Finsupp.mem_support_iff.2 hE)
    exact Finsupp.notMem_support_iff.1 this
  have hDchain : ∀ j, (chain s0 (j + 1)).D = trans P s0.D (j + 1) := by
    intro j
    induction j with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 (hlt 0))).D_eq
    | succ j ih =>
      have := ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 (hlt (j + 1)))).D_eq
      rw [this, ih]
      rfl
  have hexc : ∀ (E : Mori.PrimeDivisor s0.X) (i : ℕ), tau P i (Finsupp.single E 1) = 0 →
      DivisorWithCoeffs.roundDown (s0.A + s0.B) E ≠ 0 := by
    intro E i h
    let S := toMMPSequence' hUn hUp s0.hdlt P (N := i) (hle i)
    have h' : S.transform (Finsupp.single E (1 : ℤ)) i = 0 := by
      rw [transform_toMMPSequence_eq hUn hUp s0.hdlt P (hle i), ← tau_apply]
      exact h
    have hL2 : ∀ j, j < S.N → ∀ Q : Mori.PrimeDivisor (modelSeq s0.X S.Y j),
        Mori.RationalMap.transformPrimeDivisor (S.φ j) Q = none →
          S.transform s0.D j Q ≠ 0 := by
      intro j hj Q hQ
      rw [transform_toMMPSequence_eq hUn hUp s0.hdlt P (hle i)]
      cases j with
      | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 (hlt 0))).exc Q hQ
      | succ j =>
        have := ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 (hlt (j + 1)))).exc Q hQ
        rwa [hDchain j] at this
    have hmem := mem_support_of_transform_eq_zero S hL2 E i le_rfl h'
    exact Finsupp.mem_support_iff.1 (s0.hDS hmem)
  have hL1 : ∀ i, ¬ Mori.RationalMap.IsIsoNear (P.φ i)
      ((tau P i (DivisorWithCoeffs.roundDown (s0.A + s0.B))).supp :
        Set (modelSeq s0.X P.Y i)) := by
    intro i
    let S := toMMPSequence' hUn hUp s0.hdlt P (N := i) (hle i)
    have hS := S.transform_roundDown (i := i) le_rfl
    rw [transform_toMMPSequence_eq hUn hUp s0.hdlt P (hle i), ← tau_apply] at hS
    rw [hS]
    cases i with
    | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 (hlt 0))).notIsoNear
    | succ j => exact ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 (hlt (j + 1)))).notIsoNear
  obtain ⟨k, hk⟩ := SpecialFiniteness.exists_isIsoNear_transform_of_mmpWithScaling hB_n hUp hUn
    hXn rfl hdlt s0.hA s0.hAbig s0.hB hAS' hcentre P hP (tau P) rfl (fun i => rfl) hexc
  exact hL1 k (hk k le_rfl)

/-- The adjoint divisor of the last model is nef. -/
private theorem nef_final (s0 : St sU n α) (hc1 : s0.c = 1)
    (hlc : IsLogCanonical s0.sX n s0.K (s0.A + s0.B + s0.C0)) {N : ℕ} (hN : stop s0 = N) :
    IsRelativelyNef ℂ (modelStr s0.sX (mkP s0 hc1 hlc).sY N)
      (modelMap s0.π (mkP s0 hc1 hlc).πY N)
      (Divisor.toRDivisor (divisorSeq s0.K (mkP s0 hc1 hlc).KY N) +
        divisorSeq (s0.A + s0.B) (mkP s0 hc1 hlc).ΔY N) := by
  classical
  have h : Nef (chain s0 N) := by
    unfold stop at hN
    split_ifs at hN with h
    · have hN' : Nat.find h = N := by exact_mod_cast hN
      rw [← hN']
      exact Nat.find_spec h
    · exact absurd hN (by simp)
  cases N with
  | zero => exact h
  | succ j => exact h

/-- The conclusion, when the construction stops. -/
private theorem finite_case (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hUn : Mori.IsNormalVariety ℂ sU) (s0 : St sU n α) (hc1 : s0.c = 1)
    (hlc : IsLogCanonical s0.sX n s0.K (s0.A + s0.B + s0.C0)) (N : ℕ) (hN : stop s0 = N) :
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y)
      (_ : IsNormal Y) (_ : CompactSpace Y) (_ : LocallyOfFiniteType sY)
      (πY : Y ⟶ U) (φ : s0.X.RationalMap Y),
      πY ≫ sU = sY ∧
      RationalMap.IsLogTerminalModel s0.sX sY s0.π πY n s0.K (s0.A + s0.B) φ ∧
      (∀ P : Mori.PrimeDivisor s0.X,
        Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ s0.D.support) ∧
      ∀ W : Set Y, IsNonKltCentre sY (Mori.RationalMap.transformDivisor φ (s0.A + s0.B)) W →
        ¬ W ⊆ (RDivisor.augmentedBaseLocusOver πY (Mori.RationalMap.transformDivisor φ s0.A) :
          Set Y) := by
  classical
  let P := mkP s0 hc1 hlc
  have hPn : P.n = (N : ℕ∞) := hN
  have hNle : (N : ℕ∞) ≤ P.n := by rw [hPn]
  have hlt : ∀ k : ℕ, k < N → (k : ℕ∞) < P.n := fun k hk => by
    rw [hPn]; exact_mod_cast hk
  have hlt' : ∀ k : ℕ, k < N → (k : ℕ∞) < stop s0 := fun k hk => by
    rw [hN]; exact_mod_cast hk
  have hXp : Mori.IsProjectiveVariety ℂ s0.sX := isProjectiveVariety_aux' hUp P (i := 0) (by simp)
  haveI : IsSeparated (s0.X ↘ Limits.terminal Scheme) := by
    haveI := hXp.toIsSeparated
    rw [show (s0.X ↘ ⊤_ Scheme) = s0.sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  let S := toMMPSequence' hUn hUp s0.hdlt P hNle
  have hYp : Mori.IsProjectiveVariety ℂ (modelStr s0.sX P.sY N) :=
    isProjectiveVariety_aux' hUp P hNle
  have hYn : IsNormalVariety ℂ (modelStr s0.sX P.sY N) := isNormalVariety_aux' hUp P hNle
  have hΔN : IsDivisoriallyLogTerminal (modelStr s0.sX P.sY N) (divisorSeq (s0.A + s0.B) P.ΔY N) :=
    isDivisoriallyLogTerminal_aux' hUp s0.hdlt P N hNle
  have hNef := nef_final s0 hc1 hlc hN
  have hKN := canonical_at P hNle
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : s0.X.RationalMap (modelSeq s0.X P.Y N),
      ψ = S.composite 0 S.N (Nat.zero_le _) le_rfl := ⟨_, rfl⟩
  have hKψ : Divisor.IsCanonicalDivisor (modelStr s0.sX P.sY N) n
      (Mori.RationalMap.transformDivisor ψ s0.K) := by
    rw [hψdef]
    exact composite_isCanonicalDivisor_zero S s0.hK P.KY
      (fun i hi => P.isCanonicalDivisor i (le_trans (by exact_mod_cast hi) hNle)) S.N le_rfl
  have hψΔ : Mori.RationalMap.transformDivisor ψ (s0.A + s0.B) =
      divisorSeq (s0.A + s0.B) P.ΔY N := by
    rw [hψdef]
    exact composite_transformDivisor_zero S (fun k => divisorSeq (s0.A + s0.B) P.ΔY k)
      (fun k hk => P.ΔY_eq k (hlt k hk)) S.N le_rfl
  obtain ⟨ψ0, hψ0⟩ :=
    MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor _ hYn hKN hKψ
  have hK' : Mori.RationalMap.transformDivisor ψ s0.K =
      divisorSeq s0.K P.KY N - principalDivisor ψ0 :=
    (sub_sub_cancel _ _).symm.trans (congrArg (fun x => divisorSeq s0.K P.KY N - x) hψ0)
  have hnefφ : IsRelativelyNef ℂ (modelStr s0.sX P.sY N) (modelMap s0.π P.πY N)
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor s0.K + (s0.A + s0.B))) := by
    have e : Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor s0.K + (s0.A + s0.B)) =
        (Divisor.toRDivisor (divisorSeq s0.K P.KY N) + divisorSeq (s0.A + s0.B) P.ΔY N) +
        ∑ i : Fin 1, (fun _ => (-1 : ℝ)) i •
          Divisor.toRDivisor (principalDivisor ((fun _ => ψ0) i)) := by
      rw [map_add, hψΔ, transformDivisor_toRDivisor_aux', hK', map_sub]
      simp only [Finset.univ_unique, Finset.sum_singleton, neg_smul, one_smul]
      abel
    haveI : QuasiCompact (modelStr s0.sX P.sY N) := hYp.toIsVariety.toQuasiCompact
    rw [e]
    exact isRelativelyNef_add_sum_principal' hNef _ _
  refine ⟨modelSeq s0.X P.Y N, modelStr s0.sX P.sY N, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, modelMap s0.π P.πY N,
    ψ, P.comp_eq N hNle, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact s0.hdlt.isLogCanonical s0.hK (s0.hQ.isCartierCombination _)
  · exact hYp.isQuasiProjectiveVariety
  · exact P.isQFactorial N hNle
  · rw [hψdef]
    exact S.isNegative_composite (by rw [← hψdef]; exact hnefφ)
  · show IsDivisoriallyLogTerminal (modelStr s0.sX P.sY N)
      (Mori.RationalMap.transformDivisor ψ (s0.A + s0.B))
    rw [hψΔ]
    exact hΔN
  · show IsRelativelyNef ℂ (modelStr s0.sX P.sY N) (modelMap s0.π P.πY N)
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor s0.K + (s0.A + s0.B)))
    exact hnefφ
  · intro E hE
    have h' : S.transform (Finsupp.single E (1 : ℝ)) S.N = 0 := by
      have := composite_transformDivisor_zero S
        (fun k => S.transform (Finsupp.single E (1 : ℝ)) k) (fun k _ => rfl) S.N le_rfl
      rw [← hψdef] at this
      exact this.symm.trans hE
    have hDchain : ∀ j, j + 1 ≤ N → (chain s0 (j + 1)).D = trans P s0.D (j + 1) := by
      intro j
      induction j with
      | zero => intro hj; exact ((lkAt s0 0).props (not_nef_of_lt s0 (hlt' 0 hj))).D_eq
      | succ j ih =>
        intro hj
        have := ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 (hlt' (j + 1) hj))).D_eq
        rw [this, ih (by omega)]
        rfl
    have hL2 : ∀ j, j < S.N → ∀ Q : Mori.PrimeDivisor (modelSeq s0.X S.Y j),
        Mori.RationalMap.transformPrimeDivisor (S.φ j) Q = none →
          S.transform s0.D j Q ≠ 0 := by
      intro j hj Q hQ
      rw [transform_toMMPSequence_eq hUn hUp s0.hdlt P hNle]
      cases j with
      | zero => exact ((lkAt s0 0).props (not_nef_of_lt s0 (hlt' 0 hj))).exc Q hQ
      | succ j =>
        have := ((lkAt s0 (j + 1)).props (not_nef_of_lt s0 (hlt' (j + 1) hj))).exc Q hQ
        rwa [hDchain j hj.le] at this
    exact mem_support_of_transform_eq_zero (R := ℝ) S hL2 E S.N le_rfl h'
  · intro W hW
    rw [hψΔ] at hW
    have key := S.not_subset_augmentedBaseLocusOver s0.hAbig s0.hcentre (i := S.N) le_rfl hW
    have hψA : Mori.RationalMap.transformDivisor ψ s0.A = S.transform s0.A S.N := by
      rw [hψdef]
      exact composite_transformDivisor_zero S (fun k => S.transform s0.A k) (fun k _ => rfl)
        S.N le_rfl
    rw [hψA]
    exact key

end Construction

/-- **A special minimal model program with scaling terminates.** Suppose that
`ExistenceOfPlFlips n` and `SpecialFiniteness n` hold, where `n ≥ 1`. Let `U` be a normal
projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial normal variety `X` with
canonical divisor `K` of dimension `n`, and `(X, A + B + C)` a dlt pair with `A ≥ 0` big over `U`
without common components with `S = ⌊A + B⌋`, `B ≥ 0`, `C ≥ 0`, such that `𝐁₊(A/U)` contains no
non-klt centre of `(X, A + B + C)` and `K + A + B + C` is nef over `U`. If
`K + A + B ∼_{ℝ,U} D + α C` with `D ≥ 0`, `Supp D ⊆ S` and `α ≥ 0`, then there is a log terminal
model `φ : X ⤏ Y` of `K + A + B` over `U` such that every `φ`-exceptional prime divisor is a
component of `D` and no non-klt centre of `(Y, φ_* (A + B))` is contained in `𝐁₊(φ_* A/U)`. -/
@[mmp "lem_bsl_subtract"]
public theorem ExistenceOfPlFlips.exists_isLogTerminalModel_of_rLinearlyEquivalentOver {n : ℕ}
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n) (hn : 1 ≤ n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hXq : Fourfold.IsQFactorial sX) {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {A B C : RDivisor X} (hdlt : IsDivisoriallyLogTerminal sX (A + B + C))
    (hA : 0 ≤ A) (hAbig : A.IsBigOver π)
    (hAS : Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcentre : ∀ Z : Set X, IsNonKltCentre sX (A + B + C) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + C))
    {D : RDivisor X} {α : ℝ} (hD : 0 ≤ D)
    (hDS : D.support ⊆ (DivisorWithCoeffs.roundDown (A + B)).support) (hα : 0 ≤ α)
    (hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) (D + α • C)) :
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y)
      (_ : IsNormal Y) (_ : CompactSpace Y) (_ : LocallyOfFiniteType sY)
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧
      RationalMap.IsLogTerminalModel sX sY π πY n K (A + B) φ ∧
      (∀ P : Mori.PrimeDivisor X,
        Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ D.support) ∧
      ∀ W : Set Y, IsNonKltCentre sY (Mori.RationalMap.transformDivisor φ (A + B)) W →
        ¬ W ⊆ (RDivisor.augmentedBaseLocusOver πY (Mori.RationalMap.transformDivisor φ A) :
          Set Y) := by
  classical
  have hlc : IsLogCanonical sX n K (A + B + C) :=
    hdlt.isLogCanonical hK (hXq.isCartierCombination _)
  let s0 : St sU n α := initSt hA_n hUp hUn hXq hK hπ hπU hdlt hA hAbig hB hC hcentre hnef hD hDS hα hlin
  have hfin : stop s0 ≠ ⊤ := stop_ne_top hB_n hUp hUn s0 rfl hlc hdlt hAS hcentre
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hfin
  exact finite_case hUp hUn s0 rfl hlc N hN.symm

end MMP.BCHM
