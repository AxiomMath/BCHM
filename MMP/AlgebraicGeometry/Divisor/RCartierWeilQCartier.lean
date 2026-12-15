module
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalCoefficientSystem

/-!
# An `ℝ`-Cartier Weil divisor is `ℚ`-Cartier

Let `X` be a normal scheme and `B` a (Weil) divisor on `X` with integral coefficients. If `B`,
regarded as an `ℝ`-divisor, is an `ℝ`-linear combination `∑ sⱼ Mⱼ` of Cartier divisors `Mⱼ`, then
some positive multiple `mB` is Cartier. Indeed `B = ∑ sⱼ Mⱼ` is a linear system with integral
coefficients and integral right-hand side having a real solution, hence it has a rational solution
`yⱼ`; if `m ≥ 1` is a common denominator of the `yⱼ`, then `mB = ∑ (m yⱼ) Mⱼ` is an integral
combination of Cartier divisors.

## Main results

* `IsCartierCombination.exists_pos_nsmul_isCartier`: if a divisor `B` is `ℝ`-Cartier, then `mB`
  is Cartier for some integer `m ≥ 1`.

## Implementation notes

In [BCHM] `X` is a normal variety. Only the hypotheses under which Cartier divisors are defined
are imposed: `X` is a locally noetherian normal scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- If a divisor `B` on a normal scheme is `ℝ`-Cartier, then `mB` is Cartier for some integer
`m ≥ 1`. -/
@[mmp "lem_bcv_scaling_r_cartier_weil_q_cartier"]
public theorem IsCartierCombination.exists_pos_nsmul_isCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {B : Divisor X}
    (h : IsCartierCombination (Divisor.toRDivisor B)) :
    ∃ m : ℕ, 0 < m ∧ (m • B).IsCartier := by
  classical
  obtain ⟨n, r, L, hL, hB⟩ := h
  have hDsum : QDivisor.toRDivisor (Divisor.toQDivisor B) =
      ∑ i, r i • Divisor.toRDivisor (L i) := by
    rw [QDivisor.toRDivisor_toQDivisor]
    exact hB
  obtain ⟨y, hyD, -⟩ :=
    QDivisor.exists_rat_coeffs_of_toRDivisor_eq_sum (Divisor.toQDivisor B) L r hDsum one_pos
  let N : ℕ := ∏ i, (y i).den
  have hNpos : 0 < N := Finset.prod_pos fun i _ => (y i).den_pos
  have hn : ∀ i, ∃ z : ℤ, (N : ℚ) * y i = z := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
    refine ⟨(c : ℤ) * (y i).num, ?_⟩
    have hc' : (N : ℚ) = (y i).den * c := by exact_mod_cast hc
    calc (N : ℚ) * y i = c * (y i * (y i).den) := by rw [hc']; ring
      _ = c * (y i).num := by rw [Rat.mul_den_eq_num]
      _ = (((c : ℤ) * (y i).num : ℤ) : ℚ) := by push_cast; ring
  choose z hz using hn
  refine ⟨N, hNpos, ?_⟩
  have hEq : N • B = ∑ i, z i • L i := by
    apply Divisor.toQDivisor_injective
    have hterm : ∀ i, (N : ℤ) • (y i • Divisor.toQDivisor (L i)) =
        z i • Divisor.toQDivisor (L i) := fun i => by
      rw [← Int.cast_smul_eq_zsmul ℚ (N : ℤ), ← Int.cast_smul_eq_zsmul ℚ (z i), smul_smul]
      congr 1
      push_cast
      rw [hz i]
    rw [map_nsmul, map_sum, hyD, ← natCast_zsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hterm]
  rw [hEq]
  exact AddSubgroup.sum_mem (Divisor.cartierSubgroup (X := X)) fun i _ => (hL i).zsmul _

end MMP.Flips
