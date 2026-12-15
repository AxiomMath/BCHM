module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Non-positive log discrepancies over an snc divisor vanish

Let `Y` be a smooth variety, `S = B₁ + ⋯ + B_m` an snc divisor on `Y` and `B = ∑ bⱼ Bⱼ` an
`ℝ`-divisor supported on `S` with every `bⱼ ≤ 1`. For a divisor `F` of `k(Y)` with nonempty
center on `Y`, the log discrepancy has the form `a_ℓ(F, Y, B) = l + ∑ nⱼ (1 - bⱼ)` with `l, nⱼ`
natural numbers (`exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor`), a sum of nonnegative
terms. Hence `a_ℓ(F, Y, B) ≥ 0`, and a non-positive log discrepancy is zero.

## Main results

* `IsLogDiscrepancy.eq_zero_of_nonpos_of_isSNCDivisor`: if `a_ℓ(F, Y, B) ≤ 0` then
  `a_ℓ(F, Y, B) = 0`.

## Implementation notes

The reduced snc divisor is a `Divisor` `S` with `IsSNCDivisor`, whose components are the members
of `S.support`; the boundary `B` has support in that of `S`, and `bⱼ = B.coeff Bⱼ`. The log
discrepancy is the relation `IsLogDiscrepancy`, so the result is asserted for every value it
relates to `F`, for every canonical divisor `K` of every dimension `d`. The base field is any
perfect field rather than `ℂ`, as in `exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 4.12.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori
open scoped WithZero

/-- **Non-positive log discrepancies over an snc divisor are zero.** Let `Y` be a smooth variety
over a perfect field `k`, `S` an snc divisor on `Y` and `B` an `ℝ`-divisor with
`Supp B ⊆ Supp S` and `coeff_P B ≤ 1` for every component `P` of `S`. If `F` is a divisor of
`k(Y)` with nonempty center on `Y` and `b = a_ℓ(F, Y, B) ≤ 0`, then `b = 0`. -/
@[mmp "lem_bcv_snc_lc_place_zero"]
public theorem IsLogDiscrepancy.eq_zero_of_nonpos_of_isSNCDivisor {k : Type u} [Field k]
    [PerfectField k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : Mori.IsVariety k sY) (hsm : IsSmoothScheme sY) {S : Divisor Y}
    (hS : IsSNCDivisor sY S) {B : RDivisor Y} (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support)
    (hb1 : ∀ P ∈ S.support, B.coeff P ≤ 1) {F : Valuation Y.functionField ℤᵐ⁰}
    (hF : HasNonemptyCenter k sY F) {d : ℕ} {K : Divisor Y} {b : ℝ}
    (hb : IsLogDiscrepancy sY d K B F b) (hb0 : b ≤ 0) :
    b = 0 := by
  obtain ⟨-, ν, rfl⟩ := hF
  obtain ⟨l, n, hbeq, -⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  have hsum : 0 ≤ ∑ P ∈ S.support, (n P : ℝ) * (1 - B.coeff P) :=
    Finset.sum_nonneg fun P hP =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hb1 P hP))
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  exact le_antisymm hb0 (hbeq ▸ add_nonneg hl hsum)

end MMP.Flips
