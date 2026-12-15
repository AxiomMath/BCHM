module
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Places of non-positive log discrepancy on an snc model have coefficient one

Let `Y` be a smooth variety over a perfect field `k`, `S = B₁ + ⋯ + B_m` an snc divisor on `Y`
and `B = ∑ bⱼ Bⱼ` an `ℝ`-divisor supported on `S` with every `bⱼ ≤ 1`. If a divisor `ν` over `Y`
with centre `Z` has log discrepancy `a_ℓ(ν, Y, B) ≤ 0`, then `bⱼ = 1` for every component `Bⱼ`
containing `Z`. By `exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor` the log discrepancy is
`a_ℓ(ν, Y, B) = l + ∑ nⱼ (1 - bⱼ)` for natural numbers `l` and `nⱼ`, with `nⱼ ≥ 1` exactly when
`Z ⊆ Bⱼ`; every summand is non-negative and the sum is `≤ 0`, so each summand vanishes, and
`nⱼ ≥ 1` forces `bⱼ = 1`.

## Main results

* `coeff_eq_one_of_isLogDiscrepancy_nonpos`: the components of `S` through the centre of a
  divisor of non-positive log discrepancy have coefficient one in `B`.

## Implementation notes

A divisorial valuation of `k(Y)` with nonempty centre on `Y` is given as a divisor `ν` over `Y`
(`ProperDivisorOver`), with valuation `ν.valuation` and centre `ν.center`; every valuation with
nonempty centre (`HasNonemptyCenter`) arises from such a divisor. The boundary `B = ∑ bⱼ Bⱼ` is
any `ℝ`-divisor whose support is contained in the support of `S`, and the condition `bⱼ ≤ 1` is
imposed on the components of `S`. The base field `k` is any perfect field, whereas [BCHM] works
over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Flips

open MMP.Mori

/-- **Places of non-positive log discrepancy on an snc model.** Let `Y` be a smooth variety over a
perfect field `k`, `S` an snc divisor on `Y` and `B` an `ℝ`-divisor supported on `S` whose
coefficients along the components of `S` are at most one. If a divisor `ν` over `Y` has a log
discrepancy `a_ℓ(ν, Y, B) ≤ 0`, then every component `P` of `S` containing the centre of `ν` has
coefficient one in `B`. -/
@[mmp "lem_bcv_snc_lc_place"]
public theorem coeff_eq_one_of_isLogDiscrepancy_nonpos {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] (hY : Mori.IsVariety k sY)
    (hsm : IsSmoothScheme sY) {S : Divisor Y} (hS : IsSNCDivisor sY S) {B : RDivisor Y}
    (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support) (hB1 : ∀ P ∈ S.support, B.coeff P ≤ 1)
    (ν : ProperDivisorOver k sY) {d : ℕ} {K : Divisor Y} {b : ℝ}
    (hb : IsLogDiscrepancy sY d K B ν.valuation b) (hb0 : b ≤ 0)
    {P : Mori.PrimeDivisor Y} (hP : P ∈ S.support) (hZP : (ν.center : Set Y) ⊆ P.support) :
    B.coeff P = 1 := by
  classical
  obtain ⟨l, n, hbeq, -, hn, -, -⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  have hnn : ∀ Q ∈ S.support, 0 ≤ (n Q : ℝ) * (1 - B.coeff Q) := fun Q hQ =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hB1 Q hQ))
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hsum0 : ∑ Q ∈ S.support, (n Q : ℝ) * (1 - B.coeff Q) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 P hP
  have hnP : (n P : ℝ) ≠ 0 := by
    have : n P ≠ 0 := fun h0 => ((hn P hP).mp h0) hZP
    exact_mod_cast this
  have := (mul_eq_zero.mp h1).resolve_left hnP
  linarith

end MMP.Flips
