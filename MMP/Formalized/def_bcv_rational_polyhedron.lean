module
public import MMP.Attr
public import MMP.Formalized.def_bcv_rational_polytope_euclidean
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Rational polytopes of `ℝ`-divisors

A set `P` of `ℝ`-divisors on `X` is a *rational polytope* if there are finitely many distinct
prime divisors `E₁, …, E_r` such that every element of `P` is supported on `E₁ ∪ ⋯ ∪ E_r`, and
the set of coefficient vectors `{(coeff_{E₁} D, …, coeff_{E_r} D) : D ∈ P} ⊆ ℝ^r` is a rational
polytope of `ℝ^r` (`IsRationalPolytope`, for subsets of `Fin r → ℝ`).

## Main definitions

* `Mori.RDivisor.IsRationalPolytope`: `P` is a rational polytope of `ℝ`-divisors on `X`.

## Implementation notes

In [BCHM10] `X` is a normal variety. Only the coefficients of `ℝ`-divisors along prime divisors
enter, so `Mori.RDivisor.IsRationalPolytope` allows `X` to be an arbitrary scheme. The prime
divisors are an injective family `E : Fin r → PrimeDivisor X`, and "supported on `E₁ ∪ ⋯ ∪ E_r`"
is stated on coefficients: a prime divisor with a nonzero coefficient in some `D ∈ P` is one of
the `Eᵢ`. The empty set is a rational polytope (take `r = 0`).

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, Definition 3.7.1.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}}

/-- A set `P` of `ℝ`-divisors on `X` is a *rational polytope* if there are distinct prime
divisors `E₁, …, E_r` such that every `D ∈ P` is supported on `E₁ ∪ ⋯ ∪ E_r` and the set of
coefficient vectors `{(coeff_{E₁} D, …, coeff_{E_r} D) : D ∈ P} ⊆ ℝ^r` is a rational polytope. -/
@[expose, mmp "def_bcv_rational_polyhedron"]
public def RDivisor.IsRationalPolytope (P : Set (RDivisor X)) : Prop :=
  ∃ (r : ℕ) (E : Fin r → PrimeDivisor X), Function.Injective E ∧
    (∀ D ∈ P, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
    MMP.IsRationalPolytope ((fun D : RDivisor X => fun i => D.coeff (E i)) '' P)

end MMP.Mori
