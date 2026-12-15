module
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Rational affine subspaces of `ℝ`-divisors

A set of `ℝ`-divisors on a scheme is a *rational affine subspace* if it is a finite-dimensional
affine subspace spanned over `ℚ`: the set of all sums of a fixed `ℚ`-divisor and arbitrary real
linear combinations of finitely many further fixed `ℚ`-divisors.

## Main definitions

* `RDivisor.IsRationalAffineSubspace`: a set of `ℝ`-divisors on a scheme is a rational affine
  subspace.

## Implementation notes

`RDivisor.IsRationalAffineSubspace` is stated for an arbitrary scheme rather than a normal variety,
since it only involves the `ℝ`-vector space of `ℝ`-divisors and the inclusion of `ℚ`-divisors into
it. A set is a rational affine subspace when it equals `{D₀ + ∑ᵢ tᵢ Dᵢ : t ∈ ℝ^p}` for some
`p : ℕ`, some `ℚ`-divisor `D₀` and some family `D` of `ℚ`-divisors indexed by `Fin p`; `p = 0` is
allowed, so a single `ℚ`-divisor is a rational affine subspace.

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, Definition 3.7.1.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}}

/-- A set `V` of `ℝ`-divisors on `X` is a *rational affine subspace* if there are `p : ℕ`, a
`ℚ`-divisor `D₀` and `ℚ`-divisors `D₁, …, D_p` (a family indexed by `Fin p`) with
`V = {D₀ + ∑ᵢ tᵢ Dᵢ : t ∈ ℝ^p}`. -/
@[expose, mmp "def_bcv_rational_affine_subspace"]
public def RDivisor.IsRationalAffineSubspace (V : Set (RDivisor X)) : Prop :=
  ∃ (p : ℕ) (D₀ : QDivisor X) (D : Fin p → QDivisor X),
    V = Set.range fun t : Fin p → ℝ =>
      QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i)

end MMP.Mori
