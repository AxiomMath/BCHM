module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Non-positive log discrepancies of log smooth pairs vanish

Let `X` be a normal integral scheme of finite type over a perfect field and let `Θ` be an
`ℝ`-divisor on `X` whose coefficients lie in `[0, 1]`, such that the pair `(X, Θ)` is log smooth.
If a divisor `F` over `X` has non-positive log discrepancy with respect to `(X, Θ)`, then the log
discrepancy of `F` with respect to `(X, Θ)` is zero. The log discrepancy of `F` with respect to
`(X, Θ)` is a natural number plus a linear combination, with natural number coefficients, of the
numbers `1 - c` with `c` a coefficient of `Θ`, and `1 - c ≥ 0` because `c ≤ 1`.

## Main results

* `BCHM.IsLogSmooth.isLogDiscrepancy_eq_zero_of_nonpos`: a non-positive log discrepancy of a log
  smooth pair with boundary coefficients is zero.

## Implementation notes

A divisor over a scheme is a valuation of its function field, and the predicate
`Flips.IsLogDiscrepancy` includes the condition that the valuation has a centre on the scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- On a log smooth log pair `(X, Θ)` with `Θ` a boundary, a log discrepancy
`a_ℓ(F, X, Θ) ≤ 0` of a divisor `F` over `X` vanishes. -/
@[mmp "lem_bcv_log_smooth_centre_zero"]
public theorem IsLogSmooth.isLogDiscrepancy_eq_zero_of_nonpos [PerfectField k] {Θ : RDivisor X}
    (h : IsLogSmooth sX Θ) (hΘ : MMP.Flips.IsBoundary Θ) {n : ℕ} {K : Divisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {b : ℝ} (hb : MMP.Flips.IsLogDiscrepancy sX n K Θ F b)
    (hb0 : b ≤ 0) : b = 0 := by
  classical
  obtain ⟨a, ⟨-, -, ⟨-, ν, rfl⟩, -⟩, rfl⟩ := id hb
  have hBS : ∀ P, Θ.coeff P ≠ 0 → P ∈ (MMP.Intersection.reducedDivisor Θ).support := fun P hP => by
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
      MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf, if_pos]
    · exact one_ne_zero
    · rw [Finsupp.mem_support_iff]; exact hP
  obtain ⟨l, nn, hbeq, -⟩ := MMP.Flips.exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sX
    h.isLogPair.isNormalVariety.1 h.isSmoothScheme h.isSNCDivisor hBS ν hb
  have : 0 ≤ (1 + a) := by
    rw [hbeq]
    exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun P _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(hΘ P).2]))
  linarith

end MMP.BCHM
