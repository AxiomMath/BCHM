module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Centres of small log discrepancy over an snc divisor lie on a component

Let `Y` be a smooth variety over a perfect field `k`, `S = B₁ + ⋯ + B_m` an snc divisor on `Y`,
`B = ∑ bⱼ Bⱼ` an `ℝ`-divisor supported on `S`, and `ν` a divisor over `Y` with centre `T`. If
the log discrepancy `a_ℓ(ν, Y, B)` is `< 1`, then `T` is contained in some component `Bⱼ`.

By `exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor`, there are `l, nⱼ ∈ ℕ` with
`a_ℓ(ν, Y, B) = l + ∑ⱼ nⱼ (1 - bⱼ)` and `codim_Y T ≤ l + ∑ⱼ nⱼ`, where `nⱼ = 0` exactly when
`T ⊄ Bⱼ`. If `T` lay on no `Bⱼ`, all `nⱼ` would vanish, so `a_ℓ(ν, Y, B) = l ≥ codim_Y T ≥ 1`.

## Main results

* `exists_mem_support_center_subset_of_isLogDiscrepancy_lt_one`: if `a_ℓ(ν, Y, B) < 1`, the
  centre of `ν` lies on a component of `S`.

## Implementation notes

The coefficients `bⱼ` are arbitrary real numbers, and the only hypothesis on `ν` is
`a_ℓ(ν, Y, B) < 1`: neither `bⱼ ≤ 1` nor `a_ℓ(ν, Y, B) ≤ 0` is assumed. A divisor of the function
field `k(Y)` with nonempty centre on `Y` is represented by a `ProperDivisorOver` `ν`, with
valuation `ν.valuation` and centre `T = ν.center`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- **Centres of log discrepancy `< 1` over an snc divisor.** Let `Y` be a smooth variety over a
perfect field `k`, `S` an snc divisor on `Y` and `B` an `ℝ`-divisor with `Supp B ⊆ Supp S`. If a
divisor `ν` over `Y` has log discrepancy `a_ℓ(ν, Y, B) < 1`, then its centre is contained in some
component of `S`. -/
@[mmp "lem_bcv_snc_lc_place_nonempty"]
public theorem exists_mem_support_center_subset_of_isLogDiscrepancy_lt_one {k : Type u}
    [Field k] [PerfectField k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : Mori.IsVariety k sY) (hsm : IsSmoothScheme sY) {S : Divisor Y}
    (hS : IsSNCDivisor sY S) {B : RDivisor Y} (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support)
    (ν : ProperDivisorOver k sY) {d : ℕ} {K : Divisor Y} {b : ℝ}
    (hb : IsLogDiscrepancy sY d K B ν.valuation b) (hb1 : b < 1) :
    ∃ P ∈ S.support, (ν.center : Set Y) ⊆ P.support := by
  classical
  obtain ⟨l, n, hbeq, -, hn, -, hcod⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  by_contra hcon
  push Not at hcon
  have hn0 : ∀ P ∈ S.support, n P = 0 := fun P hP => (hn P hP).2 (hcon P hP)
  have hsum : ∑ P ∈ S.support, n P = 0 := Finset.sum_eq_zero hn0
  have h1 : (1 : ℕ∞) ≤ codimension ν.center := by
    rw [ν.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center,
      ENat.one_le_iff_ne_zero]
    exact MMP.Positivity.DivisorOver.coheight_map_genericPoint_ne_zero _
  rw [hsum, Nat.cast_zero, add_zero] at hcod
  have hl : 1 ≤ l := by exact_mod_cast h1.trans hcod
  have hsum' : ∑ P ∈ S.support, (n P : ℝ) * (1 - B.coeff P) = 0 :=
    Finset.sum_eq_zero fun P hP => by rw [hn0 P hP]; simp
  rw [hsum', add_zero] at hbeq
  have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  linarith

end MMP.Flips
