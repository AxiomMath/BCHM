module
public import MMP.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Kronecker's theorem with positive multiples

Let `ι` be a finite type and `s : ι → ℝ` a vector such that the dot product `a ⬝ᵥ s` is not an
integer for every nonzero integer vector `a : ι → ℤ`. Then the points `m • s + c`, with `m` a
positive integer and `c : ι → ℤ`, are dense in `ι → ℝ`. This strengthens Kronecker's theorem
`dense_zsmul_add_intCast`, which gives the same density with `m` ranging over all of `ℤ`.

## Main results

* `dense_setOf_pos_zsmul_add_intCast`: if `a ⬝ᵥ s` is not an integer for every nonzero integer
  vector `a`, then the points `m • s + c` with `m ≥ 1` an integer and `c` an integer vector are
  dense in `ι → ℝ`.

## Implementation notes

The finite type `ι` may be empty, in which case `ι → ℝ` is a single point. An integer vector
`c : ι → ℤ` enters `ι → ℝ` through the coordinatewise cast `ℤ → ℝ`, so that `a ⬝ᵥ s` stands for
`(fun i => (a i : ℝ)) ⬝ᵥ s`, and the condition that it is not an integer is spelled
`(fun i => (a i : ℝ)) ⬝ᵥ s ∉ Set.range ((↑) : ℤ → ℝ)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 3.7.6
-/

namespace MMP.BCHM

private lemma exists_pos_forall_int_le_abs_add {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℤ, δ ≤ |x + c| := by
  have h0 : 0 < Int.fract x := by
    rcases (Int.fract_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx ⌊x⌋
      have := Int.self_sub_floor x
      linarith
  have h1 := Int.fract_lt_one x
  refine ⟨min (Int.fract x) (1 - Int.fract x), lt_min h0 (by linarith), fun c => ?_⟩
  have hf : x = Int.fract x + ⌊x⌋ := by
    have := Int.self_sub_floor x
    linarith
  rcases le_or_gt 0 (⌊x⌋ + c) with hj | hj
  · have : (0 : ℝ) ≤ ((⌊x⌋ + c : ℤ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : ((⌊x⌋ + c : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊x⌋ + c ≤ -1)
    push_cast at this
    rw [abs_of_neg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- A nonzero integer multiple of a coordinate of `s` is never an integer. -/
lemma mul_ne_intCast_of_dotProduct_notMem_range {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ a : ι → ℤ, a ≠ 0 → (fun i => (a i : ℝ)) ⬝ᵥ s ∉ Set.range ((↑) : ℤ → ℝ))
    (i₀ : ι) {m : ℤ} (hm : m ≠ 0) (k : ℤ) : (m : ℝ) * s i₀ ≠ k := by
  classical
  intro hk
  apply hs (Pi.single i₀ m) (fun h => hm (by simpa using congrFun h i₀))
  refine ⟨k, ?_⟩
  have hcast : (fun i => (((Pi.single i₀ m : ι → ℤ) i : ℤ) : ℝ)) = Pi.single i₀ (m : ℝ) := by
    ext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [hcast, single_dotProduct]
  exact hk.symm

/-- Finitely many nonzero integer multiples of `x` stay uniformly away from the integers. -/
lemma exists_pos_le_one_forall_finset_abs_add_le {x : ℝ}
    (hx : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : ℝ) * x ≠ k) (S : Finset ℤ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ m ∈ S, m ≠ 0 → ∀ c : ℤ, η ≤ |(m : ℝ) * x + c| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨η, hη, hη1, h⟩ := ih
    by_cases ha0 : a = 0
    · refine ⟨η, hη, hη1, ?_⟩
      intro m hm hm0 c
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact absurd ha0 hm0
      · exact h m hm hm0 c
    · obtain ⟨δ, hδ, hδc⟩ := exists_pos_forall_int_le_abs_add (hx a ha0)
      refine ⟨min η δ, lt_min hη hδ, (min_le_left _ _).trans hη1, ?_⟩
      intro m hm hm0 c
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact (min_le_right _ _).trans (hδc c)
      · exact (min_le_left _ _).trans (h m hm hm0 c)

/-- Adding a small vector to a point near `x` keeps it within `ε` of `x`. -/
lemma dist_add_lt_of_dist_lt_of_norm_lt {E : Type*} [NormedAddCommGroup E] {g x h' : E} {ε : ℝ}
    (hg : dist g x < ε / 2) (h'n : ‖h'‖ < ε / 2) : dist (g + h') x < ε := by
  rw [dist_eq_norm] at hg ⊢
  calc ‖g + h' - x‖ = ‖(g - x) + h'‖ := by congr 1; abel
    _ ≤ ‖g - x‖ + ‖h'‖ := norm_add_le _ _
    _ < ε := by linarith

/-- A small vector `m • s + c` with positive `i₀`-coordinate has `m` outside `S`. -/
lemma notMem_of_norm_lt_of_pos {ι : Type*} [Fintype ι] {s : ι → ℝ} {i₀ : ι} {η : ℝ}
    (hη1 : η ≤ 1) {S : Finset ℤ} (hS : ∀ m ∈ S, m ≠ 0 → ∀ c : ℤ, η ≤ |(m : ℝ) * s i₀ + c|)
    {h : ι → ℝ} {m : ℤ} {c : ι → ℤ} (hh : h = m • s + fun i => (c i : ℝ)) (hpos : 0 < h i₀)
    (hnorm : ‖h‖ < η) : m ∉ S := by
  intro hmem
  have hhi : h i₀ = (m : ℝ) * s i₀ + c i₀ := by
    rw [hh]; simp
  have hle : h i₀ ≤ ‖h‖ := by
    have := norm_le_pi_norm h i₀
    rwa [Real.norm_eq_abs, abs_of_pos hpos] at this
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : (0 : ℝ) < (c i₀ : ℝ) := by simpa [hhi] using hpos
    have h3 : (1 : ℝ) ≤ (c i₀ : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < c i₀ by exact_mod_cast h1)
    have : (c i₀ : ℝ) = h i₀ := by simp [hhi]
    linarith
  · have := hS m hmem hm0 (c i₀)
    rw [← hhi, abs_of_pos hpos] at this
    linarith

/-- **Kronecker's theorem with positive multiples.** If `a ⬝ᵥ s` is not an integer for every
nonzero integer vector `a`, then the points `m • s + c`, with `m ≥ 1` an integer and `c` an integer
vector, are dense in `ι → ℝ`. -/
@[mmp "lem_bcv_conv_positive_multiples"]
public theorem dense_setOf_pos_zsmul_add_intCast {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ a : ι → ℤ, a ≠ 0 → (fun i => (a i : ℝ)) ⬝ᵥ s ∉ Set.range ((↑) : ℤ → ℝ)) :
    Dense {x : ι → ℝ | ∃ m : ℤ, 0 < m ∧ ∃ c : ι → ℤ, x = m • s + fun i => (c i : ℝ)} := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · intro x
    exact subset_closure ⟨1, one_pos, 0, Subsingleton.elim _ _⟩
  have hG := dense_zsmul_add_intCast s (fun a ha z hz => hs a ha ⟨z, by
    simp only [dotProduct]; exact hz.symm⟩)
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨g, hgb, m₁, c₁, hg⟩ := Metric.dense_iff.1 hG x (ε / 2) (half_pos hε)
  set N : ℤ := |m₁| + 1 with hN
  obtain ⟨η, hη, hη1, hηS⟩ := exists_pos_le_one_forall_finset_abs_add_le
    (fun _ hm k => mul_ne_intCast_of_dotProduct_notMem_range hs i₀ hm k) (Finset.Icc (-N) N)
  set ρ : ℝ := min η (ε / 2)
  have hρ0 : 0 < ρ := lt_min hη (half_pos hε)
  have hρη : ρ ≤ η := min_le_left _ _
  have hρε : ρ ≤ ε / 2 := min_le_right _ _
  let U : Set (ι → ℝ) := {y | 0 < y i₀ ∧ ‖y‖ < ρ}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply i₀)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hUne : U.Nonempty := by
    refine ⟨Pi.single i₀ (ρ / 2), by simpa using half_pos hρ0, ?_⟩
    refine (pi_norm_lt_iff hρ0).2 (fun i => ?_)
    by_cases h : i = i₀
    · subst h
      simp only [Pi.single_eq_same, Real.norm_eq_abs]
      rw [abs_of_pos (half_pos hρ0)]
      linarith
    · simpa [Pi.single_apply, h] using hρ0
  obtain ⟨h, ⟨hpos, hnorm⟩, m, c, hh⟩ := dense_iff_inter_open.1 hG U hUo hUne
  have hm := notMem_of_norm_lt_of_pos hη1 hηS hh hpos (hnorm.trans_le hρη)
  have hm' : m < -N ∨ N < m := by
    simpa only [Finset.mem_Icc, not_and_or, not_le] using hm
  have hN1 : -|m₁| ≤ m₁ := neg_abs_le m₁
  have hnorm' : ‖h‖ < ε / 2 := lt_of_lt_of_le hnorm hρε
  rcases hm' with hlt | hgt
  · refine ⟨g + -h, ?_, -m + m₁, by omega, -c + c₁, ?_⟩
    · exact dist_add_lt_of_dist_lt_of_norm_lt hgb (by rwa [norm_neg])
    · rw [hg, hh]
      ext i
      simp
      ring
  · refine ⟨g + h, ?_, m + m₁, by omega, c + c₁, ?_⟩
    · exact dist_add_lt_of_dist_lt_of_norm_lt hgb hnorm'
    · rw [hg, hh]
      ext i
      simp
      ring

end MMP.BCHM
