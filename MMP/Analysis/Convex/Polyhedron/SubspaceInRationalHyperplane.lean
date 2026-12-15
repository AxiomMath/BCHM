module
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# A proper rational affine subspace lies in a rational hyperplane

Let `ι` and `κ` be finite types, let `d₀ : ι → ℚ` and let `d : κ → ι → ℚ`. If the real affine
subspace `A = {d₀ + ∑ i, u i • d i | u : κ → ℝ}` of `ι → ℝ` is not all of `ι → ℝ`, then there is
a nonzero `b : ι → ℚ` with `b ⬝ᵥ x = b ⬝ᵥ d₀` for every `x ∈ A`; that is, `A` lies in the
rational hyperplane `{x | b ⬝ᵥ x = b ⬝ᵥ d₀}`.

## Main results

* `exists_ne_zero_forall_dotProduct_add_sum_smul_eq`: a proper real affine subspace spanned by
  rational vectors lies in a rational hyperplane.

## Implementation notes

Rational vectors are maps into `ℚ`, cast coordinatewise to `ℝ`. When `ι` is empty, `ι → ℝ` is a
single point, so no affine subspace of it is proper and
`exists_ne_zero_forall_dotProduct_add_sum_smul_eq` holds vacuously; hence no nonemptiness
assumption on `ι` is needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

namespace MMP.BCHM

open Matrix

/-- **A proper rational affine subspace lies in a rational hyperplane.** If `d₀ : ι → ℚ` and
`d : κ → ι → ℚ` are such that the set `{d₀ + ∑ i, u i • d i | u : κ → ℝ}` is not all of `ι → ℝ`,
then there is a nonzero `b : ι → ℚ` with `b ⬝ᵥ (d₀ + ∑ i, u i • d i) = b ⬝ᵥ d₀` for every
`u : κ → ℝ`, all vectors cast coordinatewise to `ℝ`. -/
@[mmp "lem_bcv_conv_subspace_in_hyperplane"]
public theorem exists_ne_zero_forall_dotProduct_add_sum_smul_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (d₀ : ι → ℚ) (d : κ → ι → ℚ)
    (h : Set.range (fun u : κ → ℝ =>
      (fun j => (d₀ j : ℝ)) + ∑ i, u i • fun j => (d i j : ℝ)) ≠ Set.univ) :
    ∃ b : ι → ℚ, b ≠ 0 ∧ ∀ u : κ → ℝ,
      (fun j => (b j : ℝ)) ⬝ᵥ ((fun j => (d₀ j : ℝ)) + ∑ i, u i • fun j => (d i j : ℝ)) =
        (fun j => (b j : ℝ)) ⬝ᵥ fun j => (d₀ j : ℝ) := by
  classical
  set W : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (Set.range d)
  have hW : W < ⊤ := by
    refine lt_top_iff_ne_top.2 fun hWtop => h ?_
    have hc : ∀ j : ι, ∃ c : κ → ℚ, ∑ i, c i • d i = Pi.single j 1 := by
      intro j
      have : (Pi.single j (1 : ℚ) : ι → ℚ) ∈ W := by rw [hWtop]; trivial
      exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 this
    choose c hc using hc
    refine Set.eq_univ_of_forall fun x => ?_
    refine ⟨fun i => ∑ j, (x j - (d₀ j : ℝ)) * (c j i : ℝ), ?_⟩
    have h1 : ∀ j : ι, ∑ i, (c j i : ℝ) • (fun l => (d i l : ℝ)) =
        fun l => ((Pi.single j (1 : ℚ) : ι → ℚ) l : ℝ) := by
      intro j
      funext l
      have := congrFun (hc j) l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this
    have h2 : (∑ i, (∑ j, (x j - (d₀ j : ℝ)) * (c j i : ℝ)) • fun l => (d i l : ℝ)) =
        fun l => x l - (d₀ l : ℝ) := by
      calc (∑ i, (∑ j, (x j - (d₀ j : ℝ)) * (c j i : ℝ)) • fun l => (d i l : ℝ))
          = ∑ j, (x j - (d₀ j : ℝ)) • ∑ i, (c j i : ℝ) • (fun l => (d i l : ℝ)) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = fun l => x l - (d₀ l : ℝ) := by
            simp only [h1]
            funext l
            simp [Finset.sum_apply, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ)]
    show (fun j => (d₀ j : ℝ)) + _ = x
    rw [h2]
    funext l
    simp
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hW inferInstance
  have hφW : ∀ i, φ (d i) = 0 := by
    intro i
    have : φ (d i) ∈ W.map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hφ] at this
    exact (Submodule.mem_bot ℚ).1 this
  have hφx : ∀ x : ι → ℚ, φ x = ∑ j, x j * φ (Pi.single j 1) := by
    intro x
    have e : x = ∑ j, x j • (Pi.single j 1 : ι → ℚ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    calc φ x = φ (∑ j, x j • (Pi.single j 1 : ι → ℚ)) := congrArg φ e
      _ = _ := by simp [map_sum]
  refine ⟨fun j => φ (Pi.single j 1), ?_, ?_⟩
  · intro hb
    apply hφ0
    refine LinearMap.ext fun x => ?_
    rw [hφx x]
    simp [congrFun hb]
  · intro u
    have hbd : ∀ i, (fun j => ((φ (Pi.single j 1) : ℚ) : ℝ)) ⬝ᵥ (fun j => (d i j : ℝ)) = 0 := by
      intro i
      have := hφx (d i)
      rw [hφW i] at this
      have h3 : (∑ j, d i j * φ (Pi.single j 1) : ℚ) = 0 := this.symm
      simp only [dotProduct]
      have h4 : ((∑ j, d i j * φ (Pi.single j 1) : ℚ) : ℝ) = 0 := by rw [h3]; simp
      push_cast at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [dotProduct_add, dotProduct_sum]
    simp [dotProduct_smul, hbd]

end MMP.BCHM
