module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.ReducedSncBoundary
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.UpperStability
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.AdjointIdealComparison
public import MMP.AlgebraicGeometry.Divisor.RegularWeilCartier
public import MMP.AlgebraicGeometry.Resolution.Surface.CastelnuovoContraction

/-!
# Rational perturbation of a real divisor preserving the multiplier ideal

Let `X` be a smooth variety over a field `k` of characteristic zero and `D = ∑ᵢ dᵢ Pᵢ` an
effective `ℝ`-divisor with distinct prime components `Pᵢ`. For every `ε > 0` there is an
effective `ℚ`-divisor `D' = ∑ᵢ d'ᵢ Pᵢ` with `dᵢ ≤ d'ᵢ < dᵢ + ε` such that the multiplier ideal
`𝒥(X, D')` and the adjoint ideal `𝒥_{0,D'}` of `D'` with reduced boundary `0`, computed on a log
resolution of `(X, D')`, are both equal to the multiplier ideal `𝒥(X, D)`:
`𝒥(X, D') = 𝒥(X, D) = 𝒥_{0,D'}`.

## Main results

* `Intersection.exists_qDivisor_perturbation_isMultiplierIdeal`: for every `ε > 0`, an
  effective `ℚ`-divisor `D'` supported on the components of `D`, with `dᵢ ≤ d'ᵢ < dᵢ + ε`, such
  that `𝒥(X, D') = 𝒥(X, D) = 𝒥_{0,D'}`.

## Implementation notes

* `D` is an `ℝ`-Cartier divisor whose Weil `ℝ`-divisor (`Intersection.IsWeilRDivisorOf`) is
  `∑ᵢ dᵢ Pᵢ`; the components, coefficients and effectivity of `D` are those of this Weil
  `ℝ`-divisor. The divisor `D'` is a Weil `ℚ`-divisor, as the adjoint ideal
  `Fourfold.IsReducedAdjointIdealOn` requires. That `D'` is supported on the components of `D`
  with `dᵢ ≤ d'ᵢ < dᵢ + ε` is stated coefficientwise; effectivity of `D'` follows.
* `𝒥(X, D')` is the multiplier ideal of any `ℝ`-Cartier divisor whose Weil `ℝ`-divisor is `D'`;
  on a smooth variety such a divisor exists. A multiplier ideal is a predicate on subsets of `K(X)`
  (`Intersection.IsMultiplierIdeal`), unique by `Intersection.existsUnique_isMultiplierIdeal`,
  so `𝒥(X, D') = 𝒥(X, D)` says that the multiplier-ideal predicates of `D'` and of `D` agree.
* The adjoint ideal `𝒥_{0,D'}` is computed on a log resolution `μ : Y → X` of `(X, D')`, and
  `𝒥(X, D) = 𝒥_{0,D'}` says that `𝒥_{0,D'}`, computed on any such `μ`, is `𝒥(X, D)`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor QDivisor)

/-- On a smooth variety every `ℝ`-divisor is the Weil `ℝ`-divisor of an `ℝ`-Cartier divisor. -/
private theorem exists_isWeilRDivisorOf_of_isSmoothScheme {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hXs : MMP.Mori.IsSmoothScheme sX) (E : RDivisor X) :
    ∃ D : RCartierDivisor X, IsWeilRDivisorOf D E := by
  classical
  have hreg := MMP.Resolution.Bridges.isRegular_of_isSmoothScheme sX hXs
  choose A hA using fun P : MMP.Mori.PrimeDivisor X =>
    (MMP.Resolution.Bridges.uniqueFactorization_and_exists_isWeilDivisorOfCartier).2 X hreg
      (Finsupp.single P 1)
  let e := E.support.equivFin
  let P : Fin E.support.card → MMP.Mori.PrimeDivisor X := fun i => (e.symm i).1
  refine ⟨∑ i, A (P i) ⊗ₜ E (P i), E.support.card, fun i => E (P i), fun i => A (P i),
    fun i => Finsupp.single (P i) 1, rfl, fun i => hA _, ?_⟩
  have h1 : ∀ i, E (P i) • MMP.Mori.Divisor.toRDivisor (Finsupp.single (P i) 1 : Divisor X) =
      Finsupp.single (P i) (E (P i)) := by
    intro i
    ext Q
    simp only [MMP.Mori.DivisorWithCoeffs.coeff_apply] at *
    simp only [MMP.Mori.Divisor.toRDivisor, Finsupp.smul_apply, smul_eq_mul]
    change E (P i) * ((Finsupp.single (P i) (1 : ℤ) Q : ℤ) : ℝ) = Finsupp.single (P i) (E (P i)) Q
    by_cases hQ : P i = Q
    · subst hQ; simp
    · simp [Finsupp.single_apply, hQ]
  simp_rw [h1]
  rw [Equiv.sum_comp e.symm (fun x : E.support => Finsupp.single x.1 (E x.1)),
    Finset.sum_coe_sort E.support (fun x => Finsupp.single x (E x))]
  exact (Finsupp.sum_single E).symm

/-- **Rational perturbation.** Let `X` be a smooth variety over a field of characteristic zero,
`D = ∑ᵢ dᵢ Pᵢ` an effective `ℝ`-divisor (with Weil `ℝ`-divisor `wD`) and `ε > 0`. There is a
`ℚ`-divisor `D' = ∑ᵢ (dᵢ + tᵢ) Pᵢ` with `0 ≤ tᵢ < ε` such that `𝒥(X, D') = 𝒥(X, D)` and every
reduced-boundary adjoint ideal `𝒥_{0,D'}` is `𝒥(X, D)`. -/
@[mmp "lem_ami_rational_perturbation"]
public theorem exists_qDivisor_perturbation_isMultiplierIdeal {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsVariety k sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    {D : RCartierDivisor X} {wD : RDivisor X} (hw : IsWeilRDivisorOf D wD)
    (hD : WeilRDivisor.IsEffective wD) {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : QDivisor X,
      (∀ P, wD.coeff P = 0 → D'.coeff P = 0) ∧
      (∀ P, wD.coeff P ≤ (D'.coeff P : ℝ) ∧ (D'.coeff P : ℝ) < wD.coeff P + ε) ∧
      (∀ D'c : RCartierDivisor X, IsWeilRDivisorOf D'c (QDivisor.toRDivisor D') →
        ∀ J, IsMultiplierIdeal sX D'c J ↔ IsMultiplierIdeal sX D J) ∧
      ∀ (Y : Scheme.{u}) (μ : Y ⟶ X) (J : X.Opens → Set X.functionField),
        MMP.Fourfold.IsReducedAdjointIdealOn sX 0 D' μ J → IsMultiplierIdeal sX D J := by
  classical
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_isMultiplierIdeal_iff_of_le_of_le sX hXs hw hD
  have hm0 : 0 < min δ ε := lt_min hδ hε
  have hq : ∀ P : MMP.Mori.PrimeDivisor X, ∃ q : ℚ,
      wD.coeff P < (q : ℝ) ∧ (q : ℝ) < wD.coeff P + min δ ε := fun P =>
    exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  let D' : QDivisor X := Finsupp.onFinset wD.support
    (fun P => if wD.coeff P = 0 then 0 else q P) (fun P hP => by
      by_cases h : wD.coeff P = 0
      · simp [h] at hP
      · exact Finsupp.mem_support_iff.mpr h)
  have hcoeff : ∀ P, D'.coeff P = if wD.coeff P = 0 then 0 else q P := fun P => rfl
  have hD' : ∀ P, D' P = if wD P = 0 then 0 else q P := fun P => rfl
  have hcoeffR : ∀ P, ((QDivisor.toRDivisor D') P) = ((D' P : ℚ) : ℝ) := fun P => rfl
  have h3 : ∀ D'c : RCartierDivisor X, IsWeilRDivisorOf D'c (QDivisor.toRDivisor D') →
      ∀ J, IsMultiplierIdeal sX D'c J ↔ IsMultiplierIdeal sX D J := by
    intro D'c hD'c J
    refine hstab D'c _ hD'c ?_ ?_ J
    · refine Finsupp.le_def.mpr fun P => ?_
      rw [hcoeffR P, hD' P]
      by_cases h : wD P = 0
      · simp [h]
      · simp only [h, if_false]
        exact (hq1 P).le
    · refine Finsupp.le_def.mpr fun P => ?_
      rw [hcoeffR P, hD' P]
      have hr : (MMP.Mori.Divisor.toRDivisor (reducedDivisorOf wD.support)) P =
          if P ∈ wD.support then 1 else 0 := by
        have := coeff_reducedDivisorOf wD.support P
        simp only [MMP.Mori.DivisorWithCoeffs.coeff_apply] at this
        change (((reducedDivisorOf wD.support) P : ℤ) : ℝ) = _
        rw [this]
        split_ifs <;> simp
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hr]
      by_cases h : wD P = 0
      · have h' : P ∉ wD.support := by simpa using h
        simp [h, h']
      · have h' : P ∈ wD.support := Finsupp.mem_support_iff.mpr h
        simp only [h, h', if_false, if_true, mul_one]
        have h2 := hq2 P
        have hmin := min_le_left δ ε
        change (q P : ℝ) < wD P + min δ ε at h2
        linarith
  refine ⟨D', fun P hP => by simp [hcoeff, hP], fun P => ?_, h3, ?_⟩
  · rw [hcoeff]
    by_cases h : wD.coeff P = 0
    · simp [h, hε]
    · simp only [h, if_false]
      exact ⟨(hq1 P).le, (hq2 P).trans_le (by linarith [min_le_right δ ε])⟩
  · intro Y μ J hJ
    obtain ⟨D'c, hD'c⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs (QDivisor.toRDivisor D')
    exact (h3 D'c hD'c J).mp ⟨Y, μ, hJ.isMultiplierIdealOn hD'c⟩

end MMP.Intersection
