module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Rational approximation of real solutions of rational linear systems

Let `A` be a matrix with rational entries and `b` a rational vector. If the system `A x = b` has a
real solution `x`, then it has rational solutions `y` arbitrarily close to `x`, which moreover
have the same sign pattern as `x`: `y i = 0` whenever `x i = 0`, and `y i` has the sign of `x i`
otherwise.

## Main results

* `Matrix.exists_rat_mulVec_eq_near`: the approximation statement above.

## Implementation notes

The matrix is indexed by arbitrary finite types `m` (rows) and `n` (columns) rather than by
`Fin r` and `Fin N`. The real system is `(A.map (↑)) *ᵥ x = (↑) ∘ b`.

The proof does not use Gaussian elimination. Let `M` be the finite-dimensional `ℚ`-subspace of `ℝ`
spanned by `1` and the coordinates of `x`. A `ℚ`-linear map `Θ : M → ℚ` with `Θ 1 = 1` sends
`x` to a rational solution, because `A` and `b` are rational. Such a `Θ` can be chosen close to the
identity on the finitely many coordinates, by approximating the values of a `ℚ`-basis of `M`
containing `1`.
-/

namespace Matrix

/-- Given a finite-dimensional `ℚ`-subspace `M` of `ℝ` containing `1` (as `w`) and finitely many
elements `v i` of `M`, there is a `ℚ`-linear map `M → ℚ` sending `w` to `1` and moving each `v i`
by less than `δ`. -/
private lemma exists_linearMap_approx (M : Submodule ℚ ℝ) [FiniteDimensional ℚ M]
    (w : M) (hw : (w : ℝ) = 1) {ι : Type*} [Fintype ι] (v : ι → M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Θ : M →ₗ[ℚ] ℚ, Θ w = 1 ∧ ∀ i, |((Θ (v i) : ℚ) : ℝ) - (v i : ℝ)| < δ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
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
    · subst h
      simp [q', he0, hw, hη]
    · simpa [q', h] using hq l
  refine ⟨e.constr ℚ q', ?_, ?_⟩
  · have h := Module.Basis.constr_basis e ℚ q' l0
    rw [he0] at h
    rw [h]
    simp [q']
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

/-- A real solution `x` of a linear system `A x = b` with rational coefficients can be
approximated to within any `ε > 0` by a rational solution `y` with the same sign pattern:
`y i = 0` when `x i = 0`, and `y i * x i > 0` when `x i ≠ 0`. -/
@[mmp "lem_voc_rational_solutions"]
public theorem exists_rat_mulVec_eq_near {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (x : n → ℝ)
    (hx : (A.map ((↑) : ℚ → ℝ)) *ᵥ x = fun i => (b i : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : n → ℚ, A *ᵥ y = b ∧ ∀ i, |(y i : ℝ) - x i| < ε ∧ (x i = 0 → y i = 0) ∧
      (x i ≠ 0 → 0 < (y i : ℝ) * x i) := by
  classical
  obtain ⟨δ, hδ, hδε, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ i, x i ≠ 0 → δ ≤ |x i| := by
    let T : Finset ℝ := insert ε ((Finset.univ.filter fun i => x i ≠ 0).image fun i => |x i|)
    have hT : T.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
    refine ⟨T.min' hT, ?_, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hε
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        exact abs_pos.2 (Finset.mem_filter.1 hi).2
    · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    · intro i hi
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  let M : Submodule ℚ ℝ := Submodule.span ℚ (insert 1 (Set.range x))
  haveI : FiniteDimensional ℚ M :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range x).insert 1)
  let w : M := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  let xs : n → M := fun i => ⟨x i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  obtain ⟨Θ, hΘw, hΘ⟩ := exists_linearMap_approx M w rfl xs hδ
  refine ⟨fun i => Θ (xs i), ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · funext j
    have h1 : ∑ i, A j i • xs i = b j • w := by
      apply Subtype.ext
      have := congrFun hx j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this
      simp [Rat.smul_def, this, w, xs]
    have h2 := congrArg Θ h1
    rw [map_sum, map_smul, hΘw] at h2
    simpa [Matrix.mulVec, dotProduct] using h2
  · exact (hΘ i).trans_le hδε
  · intro h
    have : xs i = 0 := Subtype.ext h
    simp [this]
  · intro hxi
    have h := hΘ i
    have h2 := hδx i hxi
    simp only [xs] at h
    rw [abs_lt] at h
    rcases lt_or_gt_of_ne hxi with hneg | hpos
    · rw [abs_of_neg hneg] at h2
      have : (Θ (xs i) : ℝ) < 0 := by linarith [h.2]
      exact mul_pos_of_neg_of_neg this hneg
    · rw [abs_of_pos hpos] at h2
      have : 0 < (Θ (xs i) : ℝ) := by linarith [h.1]
      exact mul_pos this hpos

end Matrix
