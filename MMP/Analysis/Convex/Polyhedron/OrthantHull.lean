module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.LocallyConvex.Separation
public import MMP.Attr

/-!
# A point lies in the open hull of points in all its orthants

Let `x ∈ ℝ^ι` for a finite index type `ι`, and for every subset `I ⊆ ι` let `y I` be a point
lying in the open orthant of `x` determined by `I`: `y I j < x j` for `j ∈ I` and
`x j < y I j` for `j ∉ I`. Then `x` is a convex combination of the points `y I` with strictly
positive weights on a nonempty family of subsets.

## Main results

* `exists_finset_pos_sum_eq_one_sum_smul_eq_of_orthant`: the statement above.

## Implementation notes

The coordinates are indexed by an arbitrary finite type `ι` rather than `{1, …, d}`; the
source's case is `ι = Fin d`. Subsets of `ι` are `Finset ι`.
-/

namespace MMP

/-- If for every subset `I` of the finite index type `ι` the point `y I` lies strictly below `x`
in the coordinates of `I` and strictly above `x` in the others, then `x` is a convex combination
of some of the `y I` with strictly positive weights. -/
@[mmp "lem_bcv_conv_orthant_hull"]
public theorem exists_finset_pos_sum_eq_one_sum_smul_eq_of_orthant {ι : Type*} [Finite ι]
    (x : ι → ℝ) (y : Finset ι → ι → ℝ)
    (hlt : ∀ I : Finset ι, ∀ j ∈ I, y I j < x j)
    (hgt : ∀ I : Finset ι, ∀ j ∉ I, x j < y I j) :
    ∃ (𝓘 : Finset (Finset ι)) (ρ : Finset ι → ℝ), 𝓘.Nonempty ∧ (∀ I ∈ 𝓘, 0 < ρ I) ∧
      ∑ I ∈ 𝓘, ρ I = 1 ∧ ∑ I ∈ 𝓘, ρ I • y I = x := by
  classical
  haveI := Fintype.ofFinite ι
  have hx : x ∈ convexHull ℝ (Set.range y) := by
    by_contra hnot
    obtain ⟨f, u, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite (Set.range y))).isClosed hnot
    have key : ∀ a : ι → ℝ, f a = ∑ j, a j * f (fun k => if j = k then 1 else 0) := by
      intro a
      exact LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) a
    set w : ι → ℝ := fun j => f (fun k => if j = k then 1 else 0) with hw
    set I : Finset ι := Finset.univ.filter (fun j => w j < 0) with hI
    have h1 : f (y I) < u := hf _ (subset_convexHull ℝ _ ⟨I, rfl⟩)
    have h2 : 0 ≤ f (y I) - f x := by
      rw [key (y I), key x, ← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro j _
      by_cases hj : j ∈ I
      · have := hlt I j hj
        have hw' : w j < 0 := by simpa [hI] using hj
        nlinarith
      · have := hgt I j hj
        have hw' : 0 ≤ w j := by simpa [hI] using hj
        nlinarith
    linarith
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, hxe⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxe
  refine ⟨s.filter (fun I => 0 < w I), w, ?_, ?_, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∑ I ∈ s, w I = 0 := by
      apply Finset.sum_eq_zero
      intro I hI
      have : ¬ 0 < w I := fun h => by
        have : I ∈ s.filter (fun I => 0 < w I) := Finset.mem_filter.2 ⟨hI, h⟩
        simp [hne] at this
      exact le_antisymm (not_lt.1 this) (hw0 I hI)
    linarith
  · intro I hI; exact (Finset.mem_filter.1 hI).2
  · rw [Finset.sum_filter_of_ne, hw1]
    intro I hI h; exact lt_of_le_of_ne (hw0 I hI) (Ne.symm h)
  · rw [Finset.sum_filter_of_ne, hxe]
    intro I hI h
    refine lt_of_le_of_ne (hw0 I hI) (fun h0 => h ?_)
    rw [← h0]; simp

end MMP
