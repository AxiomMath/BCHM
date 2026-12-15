module
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree

/-!
# The degree of a round-down grows linearly

Let `X` be a smooth proper variety of dimension `n` over a field `k`, `H` a divisor on `X` and
`D = ∑ⱼ dⱼ Dⱼ` an `ℝ`-divisor. Then `⌊mD⌋ = mD - ∑ⱼ θ_{m,j} Dⱼ` with `θ_{m,j} ∈ [0, 1)`, and by
linearity of the degree `deg_H(⌊mD⌋) = m deg_H(D) - ∑ⱼ θ_{m,j} deg_H(Dⱼ)`. Hence, with
`c₁ = ∑ⱼ |deg_H(Dⱼ)|`, `deg_H(⌊mD⌋) ≥ m deg_H(D) - c₁` for every `m`.

## Main results

* `Mori.RDivisor.exists_mul_hyperplaneDegree_sub_le_hyperplaneDegree_roundDown`:
  there is `c₁ ≥ 0` with `m deg_H(D) - c₁ ≤ deg_H(⌊mD⌋)` for every natural number `m`.

## Implementation notes

The round-down `⌊mD⌋` is `Mori.DivisorWithCoeffs.roundDown ((m : ℝ) • D)`, a divisor with
integer coefficients, and its degree is taken of its image `Mori.Divisor.toRDivisor` as an
`ℝ`-divisor. The bound is stated for every natural number `m`, including `m = 0`, where it reads
`-c₁ ≤ 0`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*
* N. Nakayama, *Zariski-decomposition and abundance*, V.1.12
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **The degree of a round-down grows linearly.** For an `ℝ`-divisor `D` on a smooth proper
variety `X` of dimension `n` and a divisor `H`, there is a real `c₁ ≥ 0` with
`m deg_H(D) - c₁ ≤ deg_H(⌊mD⌋)` for every natural number `m`. -/
@[mmp "lem_nud_growth_movable_degree_lower_bound"]
public theorem exists_mul_hyperplaneDegree_sub_le_hyperplaneDegree_roundDown {k : Type u}
    [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (H : Divisor X) (D : RDivisor X) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ m : ℕ,
      (m : ℝ) * hyperplaneDegree sX n hn H D - c₁ ≤
        hyperplaneDegree sX n hn H
          (Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D))) := by
  classical
  set L := hyperplaneDegree sX n hn H
  refine ⟨∑ P ∈ D.support, |L (Finsupp.single P 1)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun m => ?_⟩
  have key : Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) =
      (m : ℝ) • D - ∑ P ∈ D.support, Finsupp.single P (Int.fract ((m : ℝ) * D P)) := by
    refine Finsupp.ext fun P => ?_
    have h1 : ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)) P : ℝ) = ⌊(m : ℝ) * D P⌋ := by
      have := DivisorWithCoeffs.coeff_roundDown ((m : ℝ) • D) P
      simp only [DivisorWithCoeffs.coeff_apply] at this
      rw [this]
      simp
    have h2 : (∑ Q ∈ D.support, Finsupp.single Q (Int.fract ((m : ℝ) * D Q))) P =
        Int.fract ((m : ℝ) * D P) := by
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      by_cases hP : P ∈ D.support
      · simp [hP]
      · have : D P = 0 := by simpa using hP
        simp [hP, this]
    have h4 : (Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D))) P
        = ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)) P : ℝ) := rfl
    rw [h4, h1, Finsupp.sub_apply, h2, Finsupp.smul_apply, smul_eq_mul, Int.fract]
    ring
  rw [key, map_sub, map_smul, map_sum, smul_eq_mul]
  have hle : ∑ P ∈ D.support, L (Finsupp.single P (Int.fract ((m : ℝ) * D P))) ≤
      ∑ P ∈ D.support, |L (Finsupp.single P 1)| := by
    refine Finset.sum_le_sum fun P _ => ?_
    have : Finsupp.single P (Int.fract ((m : ℝ) * D P)) =
        Int.fract ((m : ℝ) * D P) • Finsupp.single P (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
    calc Int.fract ((m : ℝ) * D P) * L (Finsupp.single P 1)
        ≤ |Int.fract ((m : ℝ) * D P) * L (Finsupp.single P 1)| := le_abs_self _
      _ = Int.fract ((m : ℝ) * D P) * |L (Finsupp.single P 1)| := by
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      _ ≤ 1 * |L (Finsupp.single P 1)| :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (abs_nonneg _)
      _ = _ := one_mul _
  linarith

end MMP.Mori.RDivisor

end
