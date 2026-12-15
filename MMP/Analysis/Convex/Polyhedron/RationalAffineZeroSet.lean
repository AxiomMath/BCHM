module
public import MMP.Analysis.Convex.Polyhedron.RationalAffineSubspace
public import MMP.LinearAlgebra.Matrix.RationalApproximation
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

/-!
# Zero sets of rational affine functions

The common zero set of finitely many affine functions on a real coordinate space $\mathbb{R}^n$
whose coefficients are rational is either empty or a rational affine subspace, in the sense of
`IsRationalAffineSubspace`.

## Main results

* `eq_empty_or_isRationalAffineSubspace_setOf_dotProduct_add_eq_zero`: the common zero set of
  finitely many rational affine functions on $\mathbb{R}^n$ is empty or a rational affine subspace.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

namespace MMP.BCHM

open scoped Matrix

/-- Casting the product of a rational matrix and a rational vector to `ℝ`. -/
public lemma map_ratCast_mulVec_ratCast {m n : Type*} [Fintype n] (A : Matrix m n ℚ) (y : n → ℚ) :
    (A.map ((↑) : ℚ → ℝ)) *ᵥ (fun i => (y i : ℝ)) = fun j => (((A *ᵥ y) j : ℚ) : ℝ) := by
  funext j
  simp [Matrix.mulVec, dotProduct]

/-- The affine equations `a j ⬝ᵥ x + c j = 0` form a linear system `A x = -c`. -/
public lemma forall_dotProduct_add_eq_zero_iff {ι m : Type*} [Fintype ι] (a : m → ι → ℚ)
    (c : m → ℚ) (x : ι → ℝ) :
    (∀ j, (fun i => (a j i : ℝ)) ⬝ᵥ x + c j = 0) ↔
      ((Matrix.of a).map ((↑) : ℚ → ℝ)) *ᵥ x = fun j => ((-c j : ℚ) : ℝ) := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
  push_cast
  constructor <;> intro h <;> linarith

/-- A real vector in the kernel of a rational matrix lies in the real span of a rational basis of
the rational kernel. -/
public lemma mem_span_ratKer_of_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (v : n → ℝ) (hv : (A.map ((↑) : ℚ → ℝ)) *ᵥ v = 0) :
    v ∈ Submodule.span ℝ (Set.range fun i => fun j =>
      (((Module.finBasis ℚ (LinearMap.ker (Matrix.mulVecLin A)) i : n → ℚ) j : ℚ) : ℝ)) := by
  classical
  let K := LinearMap.ker (Matrix.mulVecLin A)
  let b := Module.finBasis ℚ K
  have hSc := Submodule.closed_of_finiteDimensional
    (Submodule.span ℝ (Set.range fun i => fun j => (((b i : n → ℚ) j : ℚ) : ℝ)))
  refine SetLike.mem_coe.1 (hSc.closure_subset ?_)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hyε⟩ := Matrix.exists_rat_mulVec_eq_near A 0 v
    (by funext j; simpa using congrFun hv j) hε
  have hyK : y ∈ K := by simpa [K] using hy
  refine ⟨fun i => (y i : ℝ), ?_, ?_⟩
  · have h1 : (⟨y, hyK⟩ : K) = ∑ i, b.repr ⟨y, hyK⟩ i • b i := (b.sum_repr _).symm
    have h2 : y = ∑ i, b.repr ⟨y, hyK⟩ i • (b i : n → ℚ) := by
      have := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at this
      exact this
    have h3 : (fun i => (y i : ℝ)) =
        ∑ i, (b.repr ⟨y, hyK⟩ i : ℝ) • fun j => (((b i : n → ℚ) j : ℚ) : ℝ) := by
      funext j
      conv_lhs => rw [h2]
      simp [Finset.sum_apply, Rat.cast_sum, Rat.smul_def]
    rw [h3]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, abs_sub_comm]
    simpa using (hyε j).1

/-- A nonempty real solution set of a rational linear system is a rational affine subspace. -/
public lemma isRationalAffineSubspace_setOf_mulVec_eq {ι m : Type*} [Fintype ι] [Fintype m]
    (A : Matrix m ι ℚ) (b : m → ℚ)
    (h : {x : ι → ℝ | (A.map ((↑) : ℚ → ℝ)) *ᵥ x = fun j => (b j : ℝ)}.Nonempty) :
    IsRationalAffineSubspace {x : ι → ℝ | (A.map ((↑) : ℚ → ℝ)) *ᵥ x = fun j => (b j : ℝ)} := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨y₀, hy₀, -⟩ := Matrix.exists_rat_mulVec_eq_near A b x₀ hx₀ one_pos
  let K := LinearMap.ker (Matrix.mulVecLin A)
  let B := Module.finBasis ℚ K
  have hd : ∀ i, A *ᵥ (B i : ι → ℚ) = 0 := fun i => by
    have := LinearMap.mem_ker.mp (B i).2
    rwa [Matrix.mulVecLin_apply] at this
  have hdr : ∀ i, (A.map ((↑) : ℚ → ℝ)) *ᵥ (fun j => (((B i : ι → ℚ) j : ℚ) : ℝ)) = 0 :=
    fun i => by
      rw [map_ratCast_mulVec_ratCast, hd]
      funext j
      simp
  refine ⟨Module.finrank ℚ K, y₀, fun i => (B i : ι → ℚ), ?_⟩
  ext x
  constructor
  · intro hx
    have hv : (A.map ((↑) : ℚ → ℝ)) *ᵥ (x - fun i => (y₀ i : ℝ)) = 0 := by
      rw [Matrix.mulVec_sub, map_ratCast_mulVec_ratCast, hy₀, hx]
      funext j
      simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (mem_span_ratKer_of_mulVec_eq_zero A _ hv)
    exact ⟨t, eq_sub_iff_add_eq'.1 ht⟩
  · rintro ⟨t, rfl⟩
    rw [Set.mem_setOf_eq, Matrix.mulVec_add, map_ratCast_mulVec_ratCast, hy₀, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hdr]
    funext j
    simp

/-- The common zero set of finitely many rational affine functions `x ↦ (a j) ⬝ᵥ x + c j` on
`ι → ℝ` is either empty or a rational affine subspace of `ι → ℝ`. -/
@[mmp "lem_bcv_poly_zero_set_subspace"]
public theorem eq_empty_or_isRationalAffineSubspace_setOf_dotProduct_add_eq_zero
    {ι m : Type*} [Fintype ι] [Finite m] (a : m → ι → ℚ) (c : m → ℚ) :
    {x : ι → ℝ | ∀ j, (fun i => (a j i : ℝ)) ⬝ᵥ x + c j = 0} = ∅ ∨
      IsRationalAffineSubspace {x : ι → ℝ | ∀ j, (fun i => (a j i : ℝ)) ⬝ᵥ x + c j = 0} := by
  haveI := Fintype.ofFinite m
  have hset : {x : ι → ℝ | ∀ j, (fun i => (a j i : ℝ)) ⬝ᵥ x + c j = 0} =
      {x : ι → ℝ | ((Matrix.of a).map ((↑) : ℚ → ℝ)) *ᵥ x = fun j => ((-c j : ℚ) : ℝ)} :=
    Set.ext fun x => forall_dotProduct_add_eq_zero_iff a c x
  rw [hset]
  exact (Set.eq_empty_or_nonempty _).imp_right
    (isRationalAffineSubspace_setOf_mulVec_eq (Matrix.of a) fun j => -c j)

end MMP.BCHM
