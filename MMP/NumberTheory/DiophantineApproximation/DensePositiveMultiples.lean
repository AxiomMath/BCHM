module
public import MMP.NumberTheory.DiophantineApproximation.KroneckerPositiveMultiples
public import MMP.Analysis.Convex.Polyhedron.RationalHyperplane
public import MMP.Analysis.Convex.Polyhedron.HyperplaneNeUniv
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FiniteLength

/-!
# Density of positive multiples modulo a rational lattice

Let `t ∈ ℝ^d` lie in no rational affine subspace of `ℝ^d` other than `ℝ^d` itself, and let
`λ₁, …, λ_d ∈ ℚ^d` be linearly independent. Then the set
`{m t + ∑ᵢ cᵢ λᵢ | m ∈ ℤ, m ≥ 1, c ∈ ℤ^d}` is dense in `ℝ^d`. This is a form of Kronecker's
theorem: after the rational change of coordinates taking the `λᵢ` to the standard basis, the
image `s` of `t` satisfies `a ⬝ s ∉ ℤ` for every nonzero `a ∈ ℤ^d`, and the positive multiples of
`s` are dense modulo `ℤ^d`.

## Main results

* `BCHM.dense_setOf_pos_zsmul_add_sum_zsmul`: the positive integer multiples of `t`, translated
  by the lattice spanned by the `λᵢ`, are dense in `ℝ^ι`.

## Implementation notes

The ambient space is `ι → ℝ` for a finite index type `ι`, and the lattice vectors are a family
`v : ι → ι → ℚ` indexed by the same type, entering `ι → ℝ` coordinatewise through the cast
`ℚ → ℝ`; the statement for `ℝ^d` with `λ₁, …, λ_d` is the case `ι = Fin d` and `vᵢ = λᵢ`. Linear
independence is over `ℚ`, which for `d` vectors in `ℚ^d` is the same as being a basis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.7.6
-/

namespace MMP.BCHM

variable {ι : Type*} [Fintype ι]

open scoped Matrix

/-- **Density of positive multiples modulo a rational lattice.** If `t ∈ ℝ^ι` lies in no rational
affine subspace other than `ℝ^ι`, and `v : ι → ℚ^ι` is linearly independent over `ℚ`, then the
points `m t + ∑ᵢ cᵢ vᵢ` with `m ∈ ℤ`, `m ≥ 1` and `c ∈ ℤ^ι` form a dense subset of `ℝ^ι`. -/
@[mmp "lem_bcv_dense"]
public theorem dense_setOf_pos_zsmul_add_sum_zsmul {t : ι → ℝ}
    (ht : ∀ V : Set (ι → ℝ), IsRationalAffineSubspace V → t ∈ V → V = Set.univ)
    {v : ι → ι → ℚ} (hv : LinearIndependent ℚ v) :
    Dense {x : ι → ℝ | ∃ m : ℤ, 1 ≤ m ∧ ∃ c : ι → ℤ,
      x = (m : ℝ) • t + ∑ i, (c i : ℝ) • fun j => (v i j : ℝ)} := by
  classical
  set A : Matrix ι ι ℚ := Matrix.of v with hAdef
  have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hv
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hAu
  let f : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
  set N : Matrix ι ι ℝ := f A with hN
  set Br : Matrix ι ι ℝ := f A⁻¹ with hBr
  have hBN : Br * N = 1 := by
    rw [hN, hBr, ← map_mul, Matrix.nonsing_inv_mul A hAd, map_one]
  set s : ι → ℝ := t ᵥ* Br with hsdef
  have hsN : s ᵥ* N = t := by
    rw [hsdef, Matrix.vecMul_vecMul, hBN, Matrix.vecMul_one]
  have hs : ∀ a : ι → ℤ, a ≠ 0 →
      (fun i => (a i : ℝ)) ⬝ᵥ s ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro a ha ⟨z, hz⟩
    let aQ : ι → ℚ := fun i => (a i : ℚ)
    let b : ι → ℚ := A⁻¹ *ᵥ aQ
    have hb0 : b ≠ 0 := by
      intro h
      apply ha
      have h1 : A *ᵥ b = aQ := by
        simp only [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAd, Matrix.one_mulVec]
      rw [h, Matrix.mulVec_zero] at h1
      funext i
      have := congrFun h1 i
      simp only [Pi.zero_apply, aQ] at this
      simpa using this.symm
    have hbR : (fun j => (b j : ℝ)) = Br *ᵥ (fun i => (a i : ℝ)) := by
      funext j
      have := RingHom.map_mulVec (Rat.castHom ℝ) A⁻¹ aQ j
      refine this.trans ?_
      simp [aQ, hBr, f, Function.comp_def]
    have hbne : (fun j => (b j : ℝ)) ≠ 0 := by
      intro h
      apply hb0
      funext j
      have := congrFun h j
      simpa using this
    have htV : t ∈ {x : ι → ℝ | (fun j => (b j : ℝ)) ⬝ᵥ x = (((z : ℚ)) : ℝ)} := by
      change (fun j => (b j : ℝ)) ⬝ᵥ t = _
      have h2 : (fun i => (a i : ℝ)) ⬝ᵥ s = (Br *ᵥ fun i => (a i : ℝ)) ⬝ᵥ t := by
        rw [hsdef, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hbR, ← h2, ← hz]
      simp
    exact setOf_dotProduct_eq_ne_univ hbne _
      (ht _ (isRationalAffineSubspace_setOf_dotProduct_eq hb0 (z : ℚ)) htV)
  have hD := dense_setOf_pos_zsmul_add_intCast hs
  have hsurj : Function.Surjective (fun y : ι → ℝ => y ᵥ* N) := by
    intro x
    refine ⟨x ᵥ* Br, ?_⟩
    simp only [Matrix.vecMul_vecMul, hBN, Matrix.vecMul_one]
  have hcont : Continuous (fun y : ι → ℝ => y ᵥ* N) :=
    Continuous.matrix_vecMul continuous_id continuous_const
  refine (hsurj.denseRange.dense_image hcont hD).mono ?_
  rintro _ ⟨y, ⟨m, hm, c, rfl⟩, rfl⟩
  refine ⟨m, hm, c, ?_⟩
  have hc : (fun i => (c i : ℝ)) ᵥ* N = ∑ i, (c i : ℝ) • fun j => (v i j : ℝ) := by
    funext j
    simp [Matrix.vecMul, dotProduct, hN, hAdef, f, Finset.sum_apply]
  simp only [Matrix.add_vecMul]
  rw [hc, Matrix.smul_vecMul, hsN, Int.cast_smul_eq_zsmul ℝ]

end MMP.BCHM
