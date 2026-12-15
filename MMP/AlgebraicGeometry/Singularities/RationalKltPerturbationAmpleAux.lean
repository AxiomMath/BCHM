module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
Helpers of card `lem_bfd_rational_perturbation_keeping_ample`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfd_rational_perturbation_keeping_ample` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfd_rational_perturbation_keeping_ample

open CategoryTheory AlgebraicGeometry Topology Filter
open MMP.Mori





/-! ### Algebra of the divisors `∑ cᵢ Pᵢ` -/

/-- The `ℝ`-divisor `∑ i, cᵢ Pᵢ` attached to a vector of coefficients, as a linear map. -/
noncomputable def bdiv {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) : (ι → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ fun i => (Finsupp.single (P i) (1 : ℝ) : RDivisor X)

theorem bdiv_apply {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) (c : ι → ℝ) :
    bdiv P c = ∑ i, Finsupp.single (P i) (c i) := by
  simp [bdiv, Fintype.linearCombination_apply, Finsupp.smul_single]

/-- The coefficient vector of the divisor `∑ i, cᵢ Pᵢ` with `c = b₀ + ∑ⱼ sⱼ wⱼ`. -/
def cvec {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (s : Fin p → ℝ) : ι → ℝ :=
  fun i => (b₀ i : ℝ) + ∑ j, s j * (w j i : ℝ)

theorem continuous_cvec {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (i : ι) :
    Continuous fun s : Fin p → ℝ => cvec b₀ w s i := by
  unfold cvec
  fun_prop


/-- The coefficient of `∑ i, cᵢ Pᵢ` at `Pᵢ`, for injective `P`. -/
theorem sum_single_apply {R : Type*} [AddCommMonoid R] {X : Scheme.{0}} {ι : Type*}
    [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) (c : ι → R)
    (i : ι) : (∑ j, Finsupp.single (P j) (c j) : DivisorWithCoeffs R X) (P i) = c i := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg (fun h => hj (hP h))]
  · simp

/-- The coefficient of `∑ i, cᵢ Pᵢ` away from the `Pᵢ` is `0`. -/
theorem sum_single_apply_of_notMem {R : Type*} [AddCommMonoid R] {X : Scheme.{0}}
    {ι : Type*} [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} (c : ι → R)
    {Q : MMP.Mori.PrimeDivisor X} (hQ : ∀ i, P i ≠ Q) :
    (∑ j, Finsupp.single (P j) (c j) : DivisorWithCoeffs R X) Q = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (hQ j)]

/-! ### Log resolutions and strict transforms -/



theorem isSeparated_terminal {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSeparated sX] :
    IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance




/-- A property holding eventually near `t ∈ ℝ^p` holds at a rational point. -/
theorem exists_rat_of_eventually {p : ℕ} {t : Fin p → ℝ} {Q : (Fin p → ℝ) → Prop}
    (h : ∀ᶠ s in 𝓝 t, Q s) : ∃ s : Fin p → ℚ, Q (fun j => (s j : ℝ)) := by
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 h
  have hd : DenseRange fun q : Fin p → ℚ => fun j => (q j : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open hUo ⟨t, htU⟩
  exact ⟨q, hU _ hq⟩

/-! ### The klt condition is open along the rational Cartier locus -/


theorem bdiv_ne_zero_iff {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) {c c' : ι → ℝ}
    (h : ∀ i, c i ≠ 0 ↔ c' i ≠ 0) (Q : MMP.Mori.PrimeDivisor X) :
    bdiv P c Q ≠ 0 ↔ bdiv P c' Q ≠ 0 := by
  rw [bdiv_apply, bdiv_apply]
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [sum_single_apply hP, sum_single_apply hP]
    exact h i
  · push Not at hQ
    rw [sum_single_apply_of_notMem c hQ, sum_single_apply_of_notMem c' hQ]


theorem toRDivisor_sum_single {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) (c : ι → ℚ) :
    QDivisor.toRDivisor (∑ i, Finsupp.single (P i) (c i) : QDivisor X) =
      bdiv P (fun i => (c i : ℝ)) := by
  refine Finsupp.ext fun Q => ?_
  have h1 := QDivisor.coeff_toRDivisor (∑ i, Finsupp.single (P i) (c i) : QDivisor X) Q
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
  rw [h1, bdiv_apply]
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [sum_single_apply hP, sum_single_apply hP]
  · push Not at hQ
    rw [sum_single_apply_of_notMem _ hQ, sum_single_apply_of_notMem _ hQ]
    simp

theorem cvec_eq {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (s : Fin p → ℝ) :
    cvec b₀ w s = cvec b₀ w 0 + ∑ j, s j • (cvec b₀ w (Pi.single j 1) - cvec b₀ w 0) := by
  funext i
  simp [cvec, Finset.sum_apply, Pi.single_apply]

/-- The difference of two divisors `∑ i, cᵢ Pᵢ` along the parametrisation is the combination of the
`N j = D_{b⁰ + wⱼ} - D_{b⁰}`. -/
theorem bdiv_cvec_sub {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ)
    (s s' : Fin p → ℝ) :
    bdiv P (cvec b₀ w s) - bdiv P (cvec b₀ w s') =
      ∑ j, (s j - s' j) •
        (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := by
  have h : ∀ s : Fin p → ℝ, bdiv P (cvec b₀ w s) = bdiv P (cvec b₀ w 0) +
      ∑ j, s j • (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := fun s => by
    conv_lhs => rw [cvec_eq b₀ w s]
    simp [map_add, map_sum, map_smul, map_sub]
  rw [h s, h s']
  simp [sub_smul, Finset.sum_sub_distrib]

end Helpers_lem_bfd_rational_perturbation_keeping_ample
