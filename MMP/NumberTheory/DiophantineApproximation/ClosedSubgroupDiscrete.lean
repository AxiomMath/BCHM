module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import MMP.Attr

/-!
# A closed subgroup without lines is discrete

Let `E` be a finite-dimensional real normed space and `H` a closed additive subgroup of `E` that
contains no line through the origin: there is no `u ≠ 0` with `s • u ∈ H` for every `s : ℝ`.
Then the nonzero elements of `H` are bounded away from `0`: there is `ε > 0` with `ε ≤ ‖h‖` for
every `h ∈ H`, `h ≠ 0`.

The proof: otherwise pick `h_n ∈ H` with `0 < ‖h_n‖ < 1/n`; a subsequence of `h_n / ‖h_n‖`
converges to a unit vector `u`, and for each `s : ℝ` the elements `⌊s / ‖h_n‖⌋ • h_n ∈ H`
converge to `s • u`, which lies in `H` as `H` is closed. So `H` contains the line `ℝ u`.

## Main results

* `AddSubgroup.exists_pos_forall_le_norm_of_isClosed`: a closed additive subgroup of a
  finite-dimensional real normed space containing no line has its nonzero elements of norm at
  least some `ε > 0`.

## Implementation notes

The source states the result for `ℝ^d` with the maximum norm. Here the ambient space is any
finite-dimensional real normed space; `ℝ^d` with the maximum norm is `Fin d → ℝ`. Since all norms
on a finite-dimensional space are equivalent, the statement does not depend on the norm.
Finite-dimensionality is needed: in `ℓ²` the closed subgroup of sequences with `n`-th
coordinate in `(1/n) ℤ` contains no line but contains `e_n / n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7 (replacing Bump, Theorem 15.2)
-/

/-- A closed additive subgroup `H` of a finite-dimensional real normed space that contains no line
`ℝ • u`, `u ≠ 0`, is uniformly discrete at `0`: some `ε > 0` bounds the norm of every nonzero
element of `H` from below. -/
@[mmp "lem_bcv_conv_closed_subgroup_discrete"]
public theorem AddSubgroup.exists_pos_forall_le_norm_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : AddSubgroup E) (hH : IsClosed (H : Set E))
    (hline : ∀ u : E, (∀ s : ℝ, s • u ∈ H) → u = 0) :
    ∃ ε > 0, ∀ h ∈ H, h ≠ 0 → ε ≤ ‖h‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  by_contra hne
  push Not at hne
  choose h hHm h0 hlt using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) (by positivity)
  have hpos : ∀ n, 0 < ‖h n‖ := fun n => norm_pos_iff.mpr (h0 n)
  have hu : ∀ n, (‖h n‖⁻¹ • h n) ∈ Metric.sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hpos n).ne'
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  have ha0 : a = 0 := by
    apply hline
    intro s
    set r : ℕ → ℝ := fun n => ‖h (φ n)‖ with hr
    have hrpos : ∀ n, 0 < r n := fun n => hpos _
    have hr0 : Filter.Tendsto r Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => (hrpos n).le) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 := hlt (φ n)
      have h2 : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
      refine h1.le.trans ?_
      gcongr
    set k : ℕ → ℤ := fun n => ⌊s / r n⌋ with hk
    have hc : Filter.Tendsto (fun n => (k n : ℝ) * r n) Filter.atTop (nhds s) := by
      have hlow : ∀ n, s - r n ≤ (k n : ℝ) * r n := by
        intro n
        have := Int.lt_floor_add_one (s / r n)
        have h3 : (s / r n - 1) * r n ≤ (k n : ℝ) * r n :=
          mul_le_mul_of_nonneg_right (by simp only [hk]; linarith) (hrpos n).le
        have h4 : (s / r n - 1) * r n = s - r n := by
          field_simp [(hrpos n).ne']
        linarith
      have hup : ∀ n, (k n : ℝ) * r n ≤ s := by
        intro n
        have := Int.floor_le (s / r n)
        have h3 : (k n : ℝ) * r n ≤ (s / r n) * r n :=
          mul_le_mul_of_nonneg_right this (hrpos n).le
        have h4 : (s / r n) * r n = s := by field_simp [(hrpos n).ne']
        linarith
      have hl : Filter.Tendsto (fun n => s - r n) Filter.atTop (nhds s) := by
        simpa using (tendsto_const_nhds (x := s)).sub hr0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup
    have hmem : ∀ n, ((k n : ℝ) * r n) • (‖h (φ n)‖⁻¹ • h (φ n))
        ∈ (H : Set E) := by
      intro n
      have : ((k n : ℝ) * r n) • (‖h (φ n)‖⁻¹ • h (φ n)) = (k n) • h (φ n) := by
        rw [smul_smul, hr]
        simp only
        rw [mul_assoc, mul_inv_cancel₀ (hpos _).ne', mul_one, Int.cast_smul_eq_zsmul]
      rw [this]
      exact H.zsmul_mem (hHm _) _
    exact hH.mem_of_tendsto (hc.smul hlim) (Filter.Eventually.of_forall hmem)
  exact absurd ha0 (by
    intro h0'
    rw [h0'] at ha
    simp at ha)
