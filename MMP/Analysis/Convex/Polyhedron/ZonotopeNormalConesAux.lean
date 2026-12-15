module

public import Mathlib
public import MMP.Attr

/-!
The lattice points of a zonotope attached to a finite set of integer vectors, used to describe the
normal cones of a lattice zonotope (`ZonotopeNormalCones.lean`).
-/

@[expose] public section

namespace MMP.ZonotopeNormalCones


open Classical in
/-- The integer point `∑ m ∈ M, |m| - ∑ m ∈ M, ε m • m` where `ε m = 1` for `m ∈ T` and `-1`
otherwise. -/
noncomputable def zonoPt {I : Type*} (M T : Finset (I → ℤ)) (i : I) : ℤ :=
  ∑ m ∈ M, |m i| - ∑ m ∈ M, (if m ∈ T then (1 : ℤ) else -1) * m i

lemma zonoPt_nonneg {I : Type*} (M T : Finset (I → ℤ)) (i : I) : 0 ≤ zonoPt M T i := by
  classical
  unfold zonoPt
  rw [sub_nonneg]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs
  · simpa using le_abs_self (m i)
  · simpa using neg_le_abs (m i)

open Classical in
noncomputable def zonoNat {I : Type*} (M T : Finset (I → ℤ)) : I → ℕ :=
  fun i => (zonoPt M T i).toNat

lemma zonoNat_cast {I : Type*} (M T : Finset (I → ℤ)) (i : I) :
    ((zonoNat M T i : ℕ) : ℤ) = zonoPt M T i := by
  classical
  simp only [zonoNat]
  exact Int.toNat_of_nonneg (zonoPt_nonneg M T i)

open Classical in
lemma zonoPt_flip {I : Type*} (M T : Finset (I → ℤ)) (m : I → ℤ) (hm : m ∈ M) (i : I) :
    zonoPt M (if m ∈ T then T.erase m else insert m T) i =
      zonoPt M T i + 2 * (if m ∈ T then (1 : ℤ) else -1) * m i := by
  unfold zonoPt
  have h : ∀ m' ∈ M, (if m' ∈ (if m ∈ T then T.erase m else insert m T) then (1 : ℤ) else -1)
        * m' i = (if m' ∈ T then (1 : ℤ) else -1) * m' i
          - (if m' = m then 2 * (if m ∈ T then (1 : ℤ) else -1) * m i else 0) := by
    intro m' _
    by_cases h1 : m' = m
    · subst h1
      by_cases h2 : m' ∈ T <;> simp [h2] <;> ring
    · by_cases h2 : m ∈ T <;> simp [h1, h2, Finset.mem_erase, Finset.mem_insert]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hm, if_true]
  ring

end MMP.ZonotopeNormalCones
