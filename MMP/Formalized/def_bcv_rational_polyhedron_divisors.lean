module
public import MMP.Formalized.def_bcv_rational_polyhedron_euclidean
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Rational polyhedra of `ℝ`-divisors

A set `P` of `ℝ`-divisors on `X` is a *rational polyhedron* if there are finitely many pairwise
distinct prime divisors `P₁, …, P_r` of `X` such that every element of `P` is supported on
`P₁ ∪ ⋯ ∪ P_r`, and the set of coefficient vectors `{(mult_{P₁} D, …, mult_{P_r} D) : D ∈ P}` is a
rational polyhedron in `ℝ^r`, i.e. satisfies `IsRationalPolyhedron` as a subset of `Fin r → ℝ`.

## Main definitions

* `Mori.RDivisor.IsRationalPolyhedron`: `P` is a rational polyhedron of `ℝ`-divisors on `X`.

## Implementation notes

The prime divisors `P₁, …, P_r` are an injective family `Fin r → PrimeDivisor X`. That every
`D ∈ P` is supported on `P₁ ∪ ⋯ ∪ P_r` is stated combinatorially: every prime divisor with
nonzero coefficient in `D` is one of the `Pᵢ`. Since a prime divisor contained in a finite union
of prime divisors is one of them, this is the same as `Supp D ⊆ P₁ ∪ ⋯ ∪ P_r`.

The definition only uses the coefficients of `ℝ`-divisors, so it is stated for an arbitrary scheme
`X` rather than for a normal variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Definition 3.7.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}}

/-- A set `P` of `ℝ`-divisors on `X` is a *rational polyhedron* if there are pairwise distinct
prime divisors `E₁, …, E_r` such that every `D ∈ P` is supported on `E₁ ∪ ⋯ ∪ E_r` and the set of
coefficient vectors `{(mult_{E₁} D, …, mult_{E_r} D) : D ∈ P} ⊆ ℝ^r` is a rational polyhedron. -/
@[expose, mmp "def_bcv_rational_polyhedron_divisors"]
public def RDivisor.IsRationalPolyhedron (P : Set (RDivisor X)) : Prop :=
  ∃ (r : ℕ) (E : Fin r → PrimeDivisor X), Function.Injective E ∧
    (∀ D ∈ P, ∀ Γ : PrimeDivisor X, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
    MMP.IsRationalPolyhedron ((fun D : RDivisor X => fun i => D.coeff (E i)) '' P)

end MMP.Mori
