module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MMP.Attr

/-!
# One step of Fourier–Motzkin elimination

Let `a_k ∈ ℤ^σ` and `b_k ∈ ℤ` for `k` in a finite index set `ι`, and let
`K = {(x, t) ∈ ℝ^σ × ℝ : ⟨a_k, x⟩ + b_k t ≥ 0 for all k}`. Write `P = {k : b_k > 0}`,
`M = {k : b_k < 0}`, `Z = {k : b_k = 0}` and `c_{kl} = b_k a_l - b_l a_k ∈ ℤ^σ` for `k ∈ P`,
`l ∈ M`. Then the projection of `K` to `ℝ^σ` is cut out by the inequalities `⟨a_k, x⟩ ≥ 0`
for `k ∈ Z` and `⟨c_{kl}, x⟩ ≥ 0` for `k ∈ P`, `l ∈ M`.

Indeed, for fixed `x` the constraints on `t` are the lower bounds `t ≥ -⟨a_k, x⟩ / b_k`
(`k ∈ P`), the upper bounds `t ≤ -⟨a_l, x⟩ / b_l` (`l ∈ M`) and the `t`-free conditions
`⟨a_k, x⟩ ≥ 0` (`k ∈ Z`); a common `t` exists exactly when every lower bound is at most every
upper bound, which after clearing the denominators `b_k > 0`, `-b_l > 0` is `⟨c_{kl}, x⟩ ≥ 0`.

## Main results

* `image_fst_setOf_fourierMotzkin`: the projection of `K` to the first factor equals the set
  cut out by the eliminated inequalities.

## Implementation notes

* The coordinates of `ℝ^σ` are indexed by an arbitrary finite type `σ` and the inequalities
  by an arbitrary finite type `ι`, so that `σ` may itself be a sum type such as
  `Fin n ⊕ Fin (m-1)`. The pairing `⟨a, x⟩` of `a ∈ ℤ^σ` with `x ∈ ℝ^σ` is `∑ i, (a i : ℝ) * x i`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 1.2
-/

namespace MMP

/-- The pairing with `b₁ a₂ - b₂ a₁` is `b₁ ⟨a₂, x⟩ - b₂ ⟨a₁, x⟩`. -/
public lemma sum_intCast_mul_sub_mul {σ : Type*} [Fintype σ] (a₁ a₂ : σ → ℤ) (b₁ b₂ : ℤ)
    (x : σ → ℝ) :
    ∑ i, ((b₁ * a₂ i - b₂ * a₁ i : ℤ) : ℝ) * x i
      = (b₁ : ℝ) * ∑ i, (a₂ i : ℝ) * x i - (b₂ : ℝ) * ∑ i, (a₁ i : ℝ) * x i := by
  simp only [Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

/-- If every lower bound is at most every upper bound, some real number separates them. -/
public lemma exists_between_of_forall_le {ι : Type*} [Fintype ι] (p q : ι → Prop) (L U : ι → ℝ)
    (h : ∀ k l, p k → q l → L k ≤ U l) :
    ∃ t, (∀ k, p k → L k ≤ t) ∧ ∀ l, q l → t ≤ U l := by
  classical
  by_cases hP : ∃ k, p k
  · obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter p) L
      (by obtain ⟨k, hk⟩ := hP; exact ⟨k, by simp [hk]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hmax
    exact ⟨_, hmax, fun l hl => h k0 l hk0 hl⟩
  · by_cases hM : ∃ l, q l
    · obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter q) U
        (by obtain ⟨k, hk⟩ := hM; exact ⟨k, by simp [hk]⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl0 hmin
      exact ⟨_, fun k hk => (hP ⟨k, hk⟩).elim, hmin⟩
    · exact ⟨0, fun k hk => (hP ⟨k, hk⟩).elim, fun l hl => (hM ⟨l, hl⟩).elim⟩

/-- **One step of Fourier–Motzkin elimination.** The projection to `ℝ^σ` of the cone
`{(x, t) : ⟨a_k, x⟩ + b_k t ≥ 0 ∀ k}` is the set of `x` with `⟨a_k, x⟩ ≥ 0` whenever `b_k = 0`
and `⟨b_k a_l - b_l a_k, x⟩ ≥ 0` whenever `b_k > 0 > b_l`. -/
@[mmp "lem_tzn1_or_fm_step"]
public theorem image_fst_setOf_fourierMotzkin {σ ι : Type*} [Fintype σ] [Fintype ι]
    (a : ι → σ → ℤ) (b : ι → ℤ) :
    Prod.fst '' {p : (σ → ℝ) × ℝ | ∀ k, 0 ≤ ∑ i, (a k i : ℝ) * p.1 i + (b k : ℝ) * p.2} =
      {x : σ → ℝ | (∀ k, b k = 0 → 0 ≤ ∑ i, (a k i : ℝ) * x i) ∧
        ∀ k l, 0 < b k → b l < 0 →
          0 ≤ ∑ i, ((b k * a l i - b l * a k i : ℤ) : ℝ) * x i} := by
  have key : ∀ (x : σ → ℝ) k l, ∑ i, ((b k * a l i - b l * a k i : ℤ) : ℝ) * x i
      = (b k : ℝ) * ∑ i, (a l i : ℝ) * x i - (b l : ℝ) * ∑ i, (a k i : ℝ) * x i :=
    fun x k l => sum_intCast_mul_sub_mul (a k) (a l) (b k) (b l) x
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun k hk => ?_, fun k l hk hl => ?_⟩
    · simpa [hk] using hp k
    · rw [key]
      have hk' : (0:ℝ) < b k := by exact_mod_cast hk
      have hl' : (b l : ℝ) < 0 := by exact_mod_cast hl
      nlinarith [mul_nonneg (neg_nonneg.2 hl'.le) (hp k), mul_nonneg hk'.le (hp l)]
  · rintro ⟨hZ, hPM⟩
    set A : ι → ℝ := fun k => ∑ i, (a k i : ℝ) * x i with hA
    have hPM' : ∀ k l, 0 < b k → b l < 0 → 0 ≤ (b k : ℝ) * A l - (b l : ℝ) * A k := by
      intro k l hk hl
      have := hPM k l hk hl
      rwa [key] at this
    have ht : ∃ t : ℝ, (∀ k, 0 < b k → -A k / b k ≤ t) ∧ (∀ l, b l < 0 → t ≤ A l / (-b l)) := by
      refine exists_between_of_forall_le (fun k => 0 < b k) (fun l => b l < 0)
        (fun k => -A k / b k) (fun l => A l / (-b l)) fun k l hk hl => ?_
      have hk' : (0:ℝ) < b k := by exact_mod_cast hk
      have hl' : (b l : ℝ) < 0 := by exact_mod_cast hl
      rw [div_le_div_iff₀ hk' (by linarith)]
      nlinarith [hPM' k l hk hl]
    obtain ⟨t, h1, h2⟩ := ht
    refine ⟨(x, t), fun k => ?_, rfl⟩
    show 0 ≤ A k + (b k : ℝ) * t
    rcases lt_trichotomy (b k) 0 with hk | hk | hk
    · have hk' : (b k : ℝ) < 0 := by exact_mod_cast hk
      have := h2 k hk
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
    · have := hZ k hk
      simp [hk, ← hA] at this ⊢
      exact this
    · have hk' : (0:ℝ) < b k := by exact_mod_cast hk
      have := h1 k hk
      rw [div_le_iff₀ hk'] at this
      nlinarith

end MMP
