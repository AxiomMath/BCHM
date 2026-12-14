module
public import MMP.Formalized.def_bcv_rational_affine_subspace_euclidean
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Rational hyperplanes are rational affine subspaces

For a nonzero rational vector `b ∈ ℚ^ι` and a rational number `c`, the real hyperplane
`{x ∈ ℝ^ι | b ⬝ x = c}` is a rational affine subspace of `ℝ^ι` in the parametric sense of
`IsRationalAffineSubspace`: it contains a rational point, and its direction, the real kernel of
`x ↦ b ⬝ x`, is spanned by rational vectors.

## Main results

* `isRationalAffineSubspace_setOf_dotProduct_eq`: the hyperplane `{x | b ⬝ᵥ x = c}` with `b`
  rational and nonzero and `c` rational is a rational affine subspace.

## Implementation notes

The ambient space is `ι → ℝ` for a finite index type `ι`; the space `ℝ^d` of [BCHM] is the case
`ι = Fin d`. The condition `d ≥ 1` is implied by `b ≠ 0`, so it is not stated separately. The
vector `b` enters `ι → ℝ` coordinatewise through the cast `ℚ → ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

namespace MMP.BCHM

/-- Reindexing `∑ i, b (e.symm i) * t i` along an equivalence `e : ι ≃ Fin n`. -/
public theorem sum_cast_mul_comp_equiv_symm {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (b : ι → ℚ) (t : Fin n → ℝ) :
    ∑ i, (b (e.symm i) : ℝ) * t i = ∑ j, (b j : ℝ) * t (e j) := by
  rw [← Equiv.sum_comp e]
  simp

open scoped Classical in
/-- Coordinates of the parametrisation of the hyperplane `{x | b ⬝ᵥ x = c}` by `Fin n`. -/
public theorem hyperplane_param_apply {ι : Type*} {n : ℕ} (b : ι → ℚ) (c : ℚ) (j₀ : ι)
    (e : ι ≃ Fin n) (t : Fin n → ℝ) (j : ι) :
    ((fun j => (((if j = j₀ then c / b j₀ else 0 : ℚ)) : ℝ)) + ∑ i, t i • fun j =>
        ((b j₀ * (if e.symm i = j then 1 else 0) - b (e.symm i) * (if j = j₀ then 1 else 0) :
          ℚ) : ℝ)) j
      = (if j = j₀ then (c : ℝ) / b j₀ else 0) + (b j₀ : ℝ) * t (e j)
        - (if j = j₀ then (∑ i, (b (e.symm i) : ℝ) * t i) else 0) := by
  have hc : ∀ (p : Prop) [Decidable p] (q : ℚ),
      (((if p then q else 0 : ℚ)) : ℝ) = if p then (q : ℝ) else 0 := by
    intro p _ q
    split_ifs <;> simp
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [hc, Rat.cast_one, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∀ i, e.symm i = j ↔ i = e j := fun i => by
    rw [Equiv.symm_apply_eq]
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp [Finset.sum_mul, mul_comm, mul_left_comm] <;> ring

/-- The real hyperplane `{x | b ⬝ᵥ x = c}` cut out by a nonzero rational vector `b` and a rational
number `c` is a rational affine subspace of `ℝ^ι`. -/
@[mmp "lem_bcv_conv_rational_hyperplane"]
public theorem isRationalAffineSubspace_setOf_dotProduct_eq {ι : Type*} [Fintype ι]
    {b : ι → ℚ} (hb : b ≠ 0) (c : ℚ) :
    IsRationalAffineSubspace {x : ι → ℝ | (fun j => (b j : ℝ)) ⬝ᵥ x = c} := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
  have hj : (b j₀ : ℝ) ≠ 0 := by exact_mod_cast hj₀
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => if j = j₀ then c / b j₀ else 0,
    fun k j => b j₀ * (if e.symm k = j then 1 else 0) - b (e.symm k) * (if j = j₀ then 1 else 0),
    ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro hx
    refine ⟨fun k => x (e.symm k) / b j₀, ?_⟩
    funext j
    rw [hyperplane_param_apply]
    have : ∑ i, (b (e.symm i) : ℝ) * (x (e.symm i) / b j₀) = c / b j₀ := by
      rw [sum_cast_mul_comp_equiv_symm]
      simp only [Equiv.symm_apply_apply]
      have h3 : ∑ j, (b j : ℝ) * (x j / b j₀) = (∑ j, (b j : ℝ) * x j) / b j₀ := by
        rw [Finset.sum_div]
        simp [mul_div_assoc]
      rw [h3, ← hx]
      rfl
    rw [this]
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> field_simp <;> ring
  · rintro ⟨t, rfl⟩
    change ∑ j, (b j : ℝ) * _ = _
    simp only [hyperplane_param_apply]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_cast_mul_comp_equiv_symm, Finset.mul_sum]
    have : ∀ x, (b x : ℝ) * (↑(b j₀) * t (e x)) = ↑(b j₀) * (↑(b x) * t (e x)) := fun x => by ring
    simp only [this]
    field_simp
    ring

end MMP.BCHM
