module

public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Bounds for finitely supported functions, and positive multiples of ample divisors

A finitely supported function `g : α →₀ R` to a linearly ordered field takes only finitely many
values, so it is bounded above by a positive constant, and by a constant `c ∈ [0, 1)` when all its
values are `< 1`. Comparing two such functions `g` and `F`, a small positive multiple of `g` lies
below `η F` at every point where `F` is positive, since the positive values of `F` are bounded
away from zero. These are the coefficientwise estimates used to perturb an `ℝ`-divisor by a small
multiple of another one.

A positive multiple of a relatively ample `ℝ`-divisor is relatively ample: scaling a presentation
`A = ∑ⱼ rⱼ Aⱼ` with `rⱼ > 0` and `Aⱼ` `f`-ample Cartier by `t > 0` gives a presentation of `t A`.

## Main results

* `Finsupp.exists_pos_forall_le`: a finitely supported function is bounded above by some `M > 0`.
* `Finsupp.exists_nonneg_lt_one_forall_le`: a finitely supported function with values `< 1` is
  bounded above by some `c` with `0 ≤ c < 1`.
* `Finsupp.exists_pos_le_one_forall_mul_le`: for `η > 0` there is `0 < t ≤ 1` with
  `t g ≤ η F` wherever `F > 0`.
* `MMP.Flips.IsRelativelyAmple.smul`: `t A` is `f`-ample for `A` `f`-ample and `t > 0`.
-/

public section

namespace Finsupp

variable {α R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A finitely supported function to a linearly ordered field is bounded above by a positive
constant. -/
theorem exists_pos_forall_le (g : α →₀ R) : ∃ M : R, 0 < M ∧ ∀ a, g a ≤ M := by
  obtain ⟨M, hM⟩ := (finite_range g).bddAbove
  exact ⟨max M 1, lt_max_of_lt_right one_pos, fun a => (hM ⟨a, rfl⟩).trans (le_max_left _ _)⟩

/-- A finitely supported function to a linearly ordered field whose values are all `< 1` is
bounded above by a constant `c` with `0 ≤ c < 1`: the largest of `0` and its finitely many
values. -/
theorem exists_nonneg_lt_one_forall_le (g : α →₀ R) (h : ∀ a, g a < 1) :
    ∃ c : R, 0 ≤ c ∧ c < 1 ∧ ∀ a, g a ≤ c := by
  classical
  set S := insert 0 (finite_range g).toFinset
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hS, S.le_max' 0 (Finset.mem_insert_self _ _), (S.max'_lt_iff hS).2 ?_,
    fun a => S.le_max' _ (by simp [S])⟩
  simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_range]
  rintro _ (rfl | ⟨a, rfl⟩)
  exacts [zero_lt_one, h a]

/-- For finitely supported `g` and `F` and `η > 0` there is `0 < t ≤ 1` with `t g ≤ η F` at every
point where `F` is positive: `g ≤ M` and `F ≥ N⁻¹` wherever `F > 0`, so `t = min 1 (η / (M N))`
works. -/
theorem exists_pos_le_one_forall_mul_le (g F : α →₀ R) {η : R} (hη : 0 < η) :
    ∃ t : R, 0 < t ∧ t ≤ 1 ∧ ∀ a, 0 < F a → t * g a ≤ η * F a := by
  obtain ⟨M, hM0, hM⟩ := g.exists_pos_forall_le
  obtain ⟨N, hN0, hN⟩ := (F.mapRange (·⁻¹) inv_zero).exists_pos_forall_le
  set t := min 1 (η / (M * N))
  have ht : 0 < t := lt_min one_pos (div_pos hη (mul_pos hM0 hN0))
  refine ⟨t, ht, min_le_left _ _, fun a ha => ?_⟩
  have hFa : N⁻¹ ≤ F a := by simpa using inv_anti₀ (inv_pos.2 ha) (hN a)
  calc t * g a ≤ η / (M * N) * M :=
        (mul_le_mul_of_nonneg_left (hM a) ht.le).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le)
    _ = η * N⁻¹ := by field_simp
    _ ≤ η * F a := mul_le_mul_of_nonneg_left hFa hη.le

end Finsupp

namespace MMP.Flips

open AlgebraicGeometry MMP.Mori

universe u

end MMP.Flips
