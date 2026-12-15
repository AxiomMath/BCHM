module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# `ℝ`-Cartier log canonical divisors along a segment

Let `X` be a normal scheme, `K_X` a Weil divisor on `X` (in applications a canonical divisor) and
`Θ₁, Θ₂` two `ℝ`-divisors on `X` such that `K_X + Θ₁` and `K_X + Θ₂` are `ℝ`-Cartier. For every
real `t`, put `Θ_t = (1 - t) Θ₁ + t Θ₂`. Then `K_X + Θ_t` is `ℝ`-Cartier, since
`K_X + Θ_t = (1 - t)(K_X + Θ₁) + t (K_X + Θ₂)` and `ℝ`-Cartier divisors form a real vector space.

## Main results

* `IsCartierCombination.toRDivisor_add_segment`: `K_X + ((1 - t) Θ₁ + t Θ₂)` is `ℝ`-Cartier
  whenever `K_X + Θ₁` and `K_X + Θ₂` are.

## Implementation notes

In [BCHM], `X` is a normal variety and `K_X` its canonical divisor. Neither is used: the statement
holds for an arbitrary Weil divisor `K` on a locally noetherian normal scheme, which is the setting
in which `IsCartierCombination` is defined. The parameter `t` ranges over all of `ℝ`, not only
`[0, 1]`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.IsCartierCombination

open MMP.Mori

/-- Let `K` be a Weil divisor and `Θ₁, Θ₂` be `ℝ`-divisors on a normal scheme `X` with `K + Θ₁`
and `K + Θ₂` `ℝ`-Cartier. Then for every `t : ℝ` the divisor `K + ((1 - t) Θ₁ + t Θ₂)` is
`ℝ`-Cartier. -/
@[mmp "lem_bcv_log_discrepancy_segment_r_cartier"]
public theorem toRDivisor_add_segment {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {K : Divisor X} {Θ₁ Θ₂ : RDivisor X}
    (h₁ : IsCartierCombination (Divisor.toRDivisor K + Θ₁))
    (h₂ : IsCartierCombination (Divisor.toRDivisor K + Θ₂)) (t : ℝ) :
    IsCartierCombination (Divisor.toRDivisor K + ((1 - t) • Θ₁ + t • Θ₂)) := by
  obtain ⟨m, r, L, hL, h₁'⟩ := h₁
  obtain ⟨m', r', L', hL', h₂'⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => (1 - t) * r j) (fun j => t * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  have key : Divisor.toRDivisor K + ((1 - t) • Θ₁ + t • Θ₂) =
      (1 - t) • (Divisor.toRDivisor K + Θ₁) + t • (Divisor.toRDivisor K + Θ₂) := by
    have : Divisor.toRDivisor K = (1 - t) • Divisor.toRDivisor K + t • Divisor.toRDivisor K := by
      rw [← add_smul, sub_add_cancel, one_smul]
    conv_lhs => rw [this]
    simp only [smul_add]
    abel
  rw [key, h₁', h₂']
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

end MMP.Flips.IsCartierCombination
