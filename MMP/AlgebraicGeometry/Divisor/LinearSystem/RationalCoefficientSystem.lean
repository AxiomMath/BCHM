module

public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.LinearAlgebra.Matrix.RationalApproximation

/-!
# Rational coefficient systems for divisors

Let `D` be a `ℚ`-divisor and `(Gᵢ)` a finite family of divisors on a scheme `X`, and suppose
`D = ∑ xᵢ Gᵢ` as `ℝ`-divisors for some real numbers `xᵢ`. Comparing coefficients at the finitely
many prime divisors occurring in `D` or in some `Gᵢ` gives finitely many linear equations in the
`xᵢ` with integer coefficients and rational constants. A linear system over `ℚ` with a real
solution has rational solutions arbitrarily close to it, so for every `ε > 0` there are rational
numbers `yᵢ` with `D = ∑ yᵢ Gᵢ` as `ℚ`-divisors, `|yᵢ - xᵢ| < ε`, `yᵢ = 0` whenever `xᵢ = 0`, and
`yᵢ` of the sign of `xᵢ` whenever `xᵢ ≠ 0`.

## Main results

* `QDivisor.exists_rat_coeffs_of_toRDivisor_eq_sum`: the rational approximation of a real
  coefficient system for a `ℚ`-divisor.

## Implementation notes

The statement is pure linear algebra on coefficients, so no hypothesis on `X`, for instance
being a normal variety, is imposed. The divisors are indexed by an arbitrary finite type `ι`.
-/

namespace MMP.Mori.QDivisor

universe u

/-- If a `ℚ`-divisor `D` is a real linear combination `∑ xᵢ Gᵢ` of divisors `Gᵢ`, then it is a
rational linear combination `∑ yᵢ Gᵢ` with each `yᵢ` within `ε` of `xᵢ`, `yᵢ = 0` whenever
`xᵢ = 0`, and `yᵢ xᵢ > 0` whenever `xᵢ ≠ 0`. -/
@[mmp "lem_voc_divisor_coefficient_system"]
public theorem exists_rat_coeffs_of_toRDivisor_eq_sum {X : AlgebraicGeometry.Scheme.{u}}
    {ι : Type*} [Fintype ι] (D : QDivisor X) (G : ι → Divisor X) (x : ι → ℝ)
    (hD : QDivisor.toRDivisor D = ∑ i, x i • Divisor.toRDivisor (G i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ι → ℚ, D = ∑ i, y i • Divisor.toQDivisor (G i) ∧
      (∀ i, |(y i : ℝ) - x i| < ε) ∧ (∀ i, x i = 0 → y i = 0) ∧
      ∀ i, x i ≠ 0 → 0 < (y i : ℝ) * x i := by
  classical
  let S : Finset (MMP.Mori.PrimeDivisor X) :=
    D.support ∪ Finset.univ.biUnion (fun i => (G i).support)
  let A : Matrix S ι ℚ := fun E i => ((G i E.1 : ℤ) : ℚ)
  let b : S → ℚ := fun E => D E.1
  have hx : Matrix.mulVec (A.map ((↑) : ℚ → ℝ)) x = fun E => (b E : ℝ) := by
    funext E
    have h := congrArg (fun F : RDivisor X => F E.1) hD
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, b]
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply] at h
    rw [show (b E : ℝ) = (QDivisor.toRDivisor D) E.1 from rfl, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (((G i E.1 : ℤ) : ℚ) : ℝ) * x i = x i • (((G i E.1 : ℤ)) : ℝ)
    rw [smul_eq_mul, mul_comm, Rat.cast_intCast]
  obtain ⟨y, hy, hy2⟩ := Matrix.exists_rat_mulVec_eq_near A b x hx hε
  refine ⟨y, ?_, fun i => (hy2 i).1, fun i => (hy2 i).2.1, fun i => (hy2 i).2.2⟩
  refine Finsupp.ext fun E => ?_
  rw [Finsupp.finset_sum_apply]
  by_cases hE : E ∈ S
  · have := congrFun hy ⟨E, hE⟩
    simp only [Matrix.mulVec, dotProduct, A, b] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · have hD0 : D E = 0 := by
      by_contra h
      exact hE (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h))
    have hG0 : ∀ i, G i E = 0 := fun i => by
      by_contra h
      exact hE (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
    rw [hD0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (Divisor.toQDivisor (G i)) E = 0 := by
      show ((G i E : ℤ) : ℚ) = 0
      rw [hG0 i]; rfl
    rw [Finsupp.smul_apply, this, smul_zero]

end MMP.Mori.QDivisor
