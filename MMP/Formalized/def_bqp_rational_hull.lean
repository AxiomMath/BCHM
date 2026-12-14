module
public import MMP.AlgebraicGeometry.MMP.Fourfold.FiniteGeneration

/-!
# The smallest rational affine hull of an `ℝ`-divisor

Let `Δ` be an `ℝ`-divisor on a scheme `X`. The smallest affine subspace of the real vector space
of `ℝ`-divisors on `X` that is defined over `ℚ` and contains `Δ` is the set `W(Δ)` of
`ℝ`-divisors `Δ'` with `Supp Δ' ⊆ Supp Δ` such that every rational affine equation
`∑_P c_P coeff_P = c` (finitely many `c_P ∈ ℚ`, and `c ∈ ℚ`) satisfied by the coefficients of `Δ`
is also satisfied by those of `Δ'`.

## Main definitions

* `Mori.RDivisor.smallestRationalAffineHull`: the set `W(Δ)`.

## Implementation notes

Membership in `W(Δ)` is the predicate `Fourfold.IsInSmallestRationalAffineHull Δ`, and
`smallestRationalAffineHull Δ` is a transparent abbreviation of it, so
`Δ' ∈ smallestRationalAffineHull Δ` unfolds by `Set.mem_setOf_eq` to
`Fourfold.IsInSmallestRationalAffineHull Δ Δ'`. A finite family of rational numbers indexed by
prime divisors is a finitely supported function `Mori.PrimeDivisor X →₀ ℚ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
-/

namespace MMP.Mori.RDivisor

variable {X : AlgebraicGeometry.Scheme}

/-- The *smallest affine subspace of `ℝ`-divisors defined over `ℚ` containing `Δ`*: the set
`W(Δ)` of `ℝ`-divisors `Δ'` with `Supp Δ' ⊆ Supp Δ` such that for every finite family of rationals
`c_P` indexed by prime divisors and every `c ∈ ℚ` with `∑_P c_P coeff_P(Δ) = c`, also
`∑_P c_P coeff_P(Δ') = c`. -/
@[mmp "def_bqp_rational_hull"]
public abbrev smallestRationalAffineHull (Δ : RDivisor X) : Set (RDivisor X) :=
  {Δ' | MMP.Fourfold.IsInSmallestRationalAffineHull Δ Δ'}

end MMP.Mori.RDivisor
