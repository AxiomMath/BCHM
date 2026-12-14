module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MMP.Attr

/-!
# Derivations preserve radicals of stable ideals

Let `A` be a commutative `ℚ`-algebra, `J ⊆ A` an ideal and `D` a derivation of `A` with
`D(J) ⊆ J`. Then `D(√J) ⊆ √J`: if `x ^ n ∈ J`, then a suitable power of `D x` lies in `J`.

The hypothesis that `A` is a `ℚ`-algebra cannot be dropped, nor weakened to characteristic zero:
for `A = ℤ[X]`, `J = (2, X ^ 2)` and `D = d/dX` one has `D(J) ⊆ J`, while `X ∈ √J` and
`D X = 1 ∉ √J`.

## Main results

* `Derivation.map_mem_radical`: a derivation stabilising an ideal of a `ℚ`-algebra stabilises
  its radical.

## Implementation notes

* The derivation is `R`-linear for an arbitrary commutative semiring `R` over which `A` is an
  algebra; the derivations of [AT] are the case `R = ℤ` (or `R = ℚ`).

## References

* [AT] D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*
-/

namespace MMP

namespace Derivation

/-- **Derivations preserve radicals of stable ideals.** Let `A` be a commutative `ℚ`-algebra,
`J` an ideal of `A` and `D` a derivation of `A` with `D x ∈ J` for all `x ∈ J`. Then
`D x ∈ √J` for every `x ∈ √J`. -/
@[mmp "lem_tzn1_derivation_radical"]
public theorem map_mem_radical {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (D : _root_.Derivation R A A) (J : Ideal A) (hJ : ∀ x ∈ J, D x ∈ J)
    {x : A} (hx : x ∈ J.radical) : D x ∈ J.radical := by
  obtain ⟨n, hn⟩ := hx
  have key : ∀ k, k ≤ n → x ^ (n - k) * (D x) ^ (2 * k) ∈ J := by
    intro k
    induction k with
    | zero => intro _; simpa using hn
    | succ k ih =>
      intro hk
      have h0 := ih (by omega)
      have h := hJ _ h0
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      have hm' : n - (k + 1) = m := by omega
      rw [hm']
      rw [hm] at h h0
      have h2 := J.mul_mem_right (D x) h
      have e : D (x ^ (m + 1) * (D x) ^ (2 * k)) * D x
          = ((m + 1 : ℕ) : A) * (x ^ m * (D x) ^ (2 * k + 2)) +
            ((2 * k : ℕ) : A) * (D (D x)) * (x ^ (m + 1) * (D x) ^ (2 * k)) := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
        rcases k with _ | j
        · simp; ring
        · simp only [smul_eq_mul, nsmul_eq_mul]
          have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          rw [this]
          push_cast
          ring
      have h3 : ((m + 1 : ℕ) : A) * (x ^ m * (D x) ^ (2 * (k + 1))) ∈ J := by
        have h4 : ((2 * k : ℕ) : A) * (D (D x)) * (x ^ (m + 1) * (D x) ^ (2 * k)) ∈ J :=
          J.mul_mem_left _ h0
        have := J.sub_mem h2 h4
        have e3 : ((m + 1 : ℕ) : A) * (x ^ m * (D x) ^ (2 * (k + 1))) =
            D (x ^ (m + 1) * (D x) ^ (2 * k)) * D x -
            ((2 * k : ℕ) : A) * (D (D x)) * (x ^ (m + 1) * (D x) ^ (2 * k)) := by
          rw [e]; ring
        rwa [e3]
      have h5 := J.mul_mem_left (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) h3
      rw [← mul_assoc] at h5
      have : algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : A) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul]
        have : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = 1 by push_cast; field_simp]
        simp
      rwa [this, one_mul] at h5
  exact ⟨2 * n, by simpa using key n le_rfl⟩

end Derivation

end MMP
