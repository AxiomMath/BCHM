module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraIntegralClosure

/-!
# Roots of sections of weight `n e`

Let `X` be a scheme, `K ⊆ 𝒪_X` an ideal sheaf and `d ≥ 1`. The ideals of sections
`J_e = J_e(K, d)` of `K^{1/d}`, `weightedSectionIdeal K d e`, are closed under taking roots: if
`g` is a section of `𝒪_X` over an affine open, `n ≥ 1` and `g^n ∈ J_{n e}`, then `g ∈ J_e`.

On an affine open `Spec R`, the element `x = g s^{-e}` of `R[s, s^{-1}]` has `x^n ∈ A(K^{1/d})`,
so it is integral over the Rees algebra `A(K^{1/d})` (`weightedReesAlgebra`); since that
algebra is the integral closure of `R[s, K s^{-d}]` in `R[s, s^{-1}]`, it follows that
`x ∈ A(K^{1/d})`, i.e. `g ∈ J_e`.

## Main results

* `mem_weightedSectionIdeal_of_pow_mem`: if `g^n ∈ J_{n e}(K, d)(U)` with `n ≥ 1` and `d ≥ 1`,
  then `g ∈ J_e(K, d)(U)`.

## Implementation notes

* Włodarczyk works on a noetherian scheme over `ℂ` with `K` coherent. These hypotheses are not
  needed: integral closure of ideals is an ideal, commutes with localization, and is detected on
  the graded pieces of the integral closure of a Rees algebra over any commutative ring.
* The hypothesis `0 < d` is necessary. For `d = 0` and `X = Spec k[x]/(x²)`, `K = (x)`, `e = 1`,
  `n = 2`, the ideal `J_1(K, 0)` is zero while `x² = 0`, so `x` would be a counterexample.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [I. Swanson, C. Huneke, *Integral closure of ideals, rings, and modules*, London Math. Soc.
  Lecture Note Ser. 336]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Roots of sections.** If `d ≥ 1`, `n ≥ 1` and `g` is a section of `𝒪_X` over an affine open
`U` with `g ^ n ∈ J_{n e}(K, d)(U)`, then `g ∈ J_e(K, d)(U)`. -/
@[mmp "lem_tzn1_cb_sections_root"]
public theorem mem_weightedSectionIdeal_of_pow_mem {X : Scheme.{u}} (K : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) {e : ℤ} {U : X.affineOpens} {g : Γ(X, U)}
    (hg : g ^ n ∈ (weightedSectionIdeal K d (n * e)).ideal U) :
    g ∈ (weightedSectionIdeal K d e).ideal U := by
  open LaurentPolynomial in
  have hcoeff : ∀ (a : Γ(X, U)) (m k : ℤ),
      (C a * T m : Γ(X, U)[T;T⁻¹]).coeff k = if k = m then a else 0 := by
    intro a m k
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply, eq_comm]
  have hmem : (C (g ^ n) * T (-((n : ℤ) * e)) : Γ(X, U)[T;T⁻¹]) ∈
      weightedReesAlgebra K d U := by
    intro m
    show (C (g ^ n) * T (-((n : ℤ) * e)) : Γ(X, U)[T;T⁻¹]).coeff (-m) ∈ _
    rw [hcoeff]
    split_ifs with h
    · have : m = (n : ℤ) * e := by omega
      rw [this]
      exact hg
    · exact zero_mem _
  have hint := (Set.ext_iff.1 (integralClosure_adjoin_eq_weightedReesAlgebra K hd U) _).2 hmem
  have hpow : (C (g ^ n) * T (-((n : ℤ) * e)) : Γ(X, U)[T;T⁻¹]) =
      (C g * T (-e)) ^ n := by
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    congr 2
    ring
  rw [hpow] at hint
  have hx := hint.of_pow hn
  have hx' : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
    exact (Set.ext_iff.1 (integralClosure_adjoin_eq_weightedReesAlgebra K hd U) _).1 hx
  have := hx' e
  rwa [hcoeff, if_pos (by simp)] at this

end MMP

end
