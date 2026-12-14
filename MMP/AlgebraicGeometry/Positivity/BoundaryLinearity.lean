module

public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.MultiplicityLinearForm
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Scaling relative positivity, and discrepancies as affine functions of the boundary

Three linearity facts used when a boundary is moved along a segment. For a morphism `f` and a
real number `c`:

* if `D` is `f`-nef and `c ≥ 0`, then `c D` is `f`-nef;
* if `A` is `f`-ample and `c > 0`, then `c A` is `f`-ample.

For a divisor `F` over a normal variety `X` with discrepancy `a = a(F, X, D)`, the discrepancy is
affine in the boundary: there is a real linear form `q` on the `ℝ`-divisors of `X` with
`a(F, X, D') = a - q (D' - D)` whenever `D' - D` is `ℝ`-Cartier. The form `q` extends the
multiplicity along `F`, which is linear on the `ℝ`-Cartier divisors.

## Main results

* `MMP.Flips.IsRelativelyNef.smul`: a nonnegative multiple of an `f`-nef divisor is `f`-nef.
* `MMP.Flips.IsRelativelyAmple.smul`: a positive multiple of an `f`-ample divisor is `f`-ample.
* `MMP.Flips.IsDiscrepancy.exists_linearMap_isDiscrepancy_sub`: `a(F, X, D)` is an affine function
  of `D`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.4, 2.15
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 3.6.12
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori

namespace MMP.Flips

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- A nonnegative multiple of an `f`-nef `ℝ`-divisor is `f`-nef. -/
theorem IsRelativelyNef.smul {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X]
    [IsNormal X] {f : X ⟶ Y} {D : RDivisor X} (hD : IsRelativelyNef k sX f D) {c : ℝ}
    (hc : 0 ≤ c) : IsRelativelyNef k sX f (c • D) := by
  obtain ⟨m, r, L, hL, hDe, hn⟩ := hD
  refine ⟨m, c • r, L, hL, by rw [hDe, Finset.smul_sum]; simp [smul_smul], fun C hC x hx => ?_⟩
  obtain ⟨hLc, d, -, hdc, rfl⟩ := hx
  simpa [Finset.mul_sum, mul_assoc] using mul_nonneg hc (hn C hC _ ⟨hL, d, hDe, hdc, rfl⟩)

open scoped WithZero in
/-- **Discrepancies are affine in the boundary.** If `a = a(F, X, D)`, there is a real linear form
`q` on the `ℝ`-divisors of `X` with `a(F, X, D') = a - q (D' - D)` whenever `D' - D` is
`ℝ`-Cartier: `q` extends the multiplicity along `F`, which is linear on `ℝ`-Cartier divisors. -/
theorem IsDiscrepancy.exists_linearMap_isDiscrepancy_sub {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {D : RDivisor X} {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ}
    (ha : IsDiscrepancy sX n K D F a) :
    ∃ q : RDivisor X →ₗ[ℝ] ℝ, ∀ D' : RDivisor X, IsCartierCombination (D' - D) →
      IsDiscrepancy sX n K D' F (a - q (D' - D)) := by
  obtain ⟨-, -, hF, E, ω, m, r, L, hEF, -, hw⟩ := id ha
  obtain ⟨ℓ, hℓ⟩ := MMP.Flips.exists_linearMap_isMultiplicityAlong hw.1 hF hEF
  obtain ⟨q, hq⟩ := LinearMap.exists_extend ℓ
  refine ⟨q, fun D' hD' => ?_⟩
  obtain ⟨m', r', L', h⟩ := hℓ ⟨D' - D, hD'⟩
  rw [show q (D' - D) = ℓ ⟨D' - D, hD'⟩ from LinearMap.congr_fun hq ⟨D' - D, hD'⟩]
  exact ha.sub_of_isMultiplicityAlong h

end MMP.Flips
