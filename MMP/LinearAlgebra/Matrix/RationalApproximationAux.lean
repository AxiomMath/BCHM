module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_voc_rational_solutions`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_voc_rational_solutions` is a card.
-/

@[expose] public section

namespace Helpers_lem_voc_rational_solutions


/-- Given a finite-dimensional `ℚ`-subspace `M` of `ℝ` containing `1` (as `w`) and finitely many
elements `v i` of `M`, there is a `ℚ`-linear map `M → ℚ` sending `w` to `1` and moving each `v i`
by less than `δ`. -/
lemma exists_linearMap_approx (M : Submodule ℚ ℝ) [FiniteDimensional ℚ M]
    (w : M) (hw : (w : ℝ) = 1) {ι : Type*} [Fintype ι] (v : ι → M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Θ : M →ₗ[ℚ] ℚ, Θ w = 1 ∧ ∀ i, |((Θ (v i) : ℚ) : ℝ) - (v i : ℝ)| < δ := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have hli : LinearIndepOn ℚ id ({w} : Set M) := LinearIndepOn.singleton (i := w) (v := id) hw0
  let e := Module.Basis.extend hli
  have hmem : w ∈ hli.extend (Set.subset_univ _) := hli.subset_extend (Set.subset_univ _) rfl
  haveI : Finite (hli.extend (Set.subset_univ _)) := Module.Finite.finite_basis e
  haveI := Fintype.ofFinite (hli.extend (Set.subset_univ _))
  let l0 : hli.extend (Set.subset_univ _) := ⟨w, hmem⟩
  have he0 : e l0 = w := Module.Basis.extend_apply_self hli l0
  set R : ℝ := ∑ i, ∑ l, |((e.repr (v i) l : ℚ) : ℝ)| with hR
  have hR0 : 0 ≤ R := by positivity
  have hη : 0 < δ / (R + 1) := by positivity
  have hq : ∀ l, ∃ q : ℚ, |(q : ℝ) - (e l : ℝ)| < δ / (R+1) := fun l => by
    obtain ⟨q, hq⟩ := exists_rat_near (e l : ℝ) hη
    exact ⟨q, by rwa [abs_sub_comm]⟩
  choose q hq using hq
  let q' : _ → ℚ := fun l => if l = l0 then 1 else q l
  have hq' : ∀ l, |(q' l : ℝ) - (e l : ℝ)| < δ/(R+1) := by
    intro l
    by_cases h : l = l0
    · subst h; simp [q', he0, hw, hη]
    · simp only [q', if_neg h]; exact hq l
  refine ⟨e.constr ℚ q', ?_, ?_⟩
  · have h := Module.Basis.constr_basis e ℚ q' l0
    rw [he0] at h
    rw [h]; simp [q']
  · intro i
    rw [Module.Basis.constr_apply_fintype]
    have h1 : ((v i : M) : ℝ) = ∑ l, ((e.repr (v i) l : ℚ) : ℝ) * (e l : ℝ) := by
      have := congrArg Subtype.val (e.sum_repr (v i))
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at this
      push_cast at this
      exact this.symm
    have h2 : (((∑ l, e.equivFun (v i) l • q' l : ℚ)) : ℝ) =
        ∑ l, ((e.repr (v i) l : ℚ) : ℝ) * (q' l : ℝ) := by
      simp
    rw [h2, h1, ← Finset.sum_sub_distrib]
    calc |∑ l, (((e.repr (v i) l : ℚ) : ℝ) * (q' l : ℝ) -
            ((e.repr (v i) l : ℚ) : ℝ) * (e l : ℝ))|
        ≤ ∑ l, |((e.repr (v i) l : ℚ) : ℝ)| * (δ / (R+1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hq' l).le (abs_nonneg _)
      _ = (∑ l, |((e.repr (v i) l : ℚ) : ℝ)|) * (δ / (R+1)) := by rw [Finset.sum_mul]
      _ ≤ R * (δ / (R+1)) := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          exact Finset.single_le_sum (f := fun i => ∑ l, |((e.repr (v i) l : ℚ) : ℝ)|)
            (fun _ _ => by positivity) (Finset.mem_univ i)
      _ < δ := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith

end Helpers_lem_voc_rational_solutions
