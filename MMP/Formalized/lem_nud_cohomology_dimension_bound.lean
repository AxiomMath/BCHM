module
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBounds

/-!
# A dimension bound from the long exact cohomology sequence

Let `X` be a scheme over a field `k` and `0 → 𝓕₁ → 𝓕₂ → 𝓕₃ → 0` a short exact sequence of
`𝒪_X`-modules. The long exact cohomology sequence contains the exact segment
`Hⁱ(X, 𝓕₂) → Hⁱ(X, 𝓕₃) → Hⁱ⁺¹(X, 𝓕₁)`, so if the two outer `k`-vector spaces are
finite-dimensional, then so is `Hⁱ(X, 𝓕₃)`, and
`hⁱ(X, 𝓕₃) ≤ hⁱ(X, 𝓕₂) + hⁱ⁺¹(X, 𝓕₁)`.

## Main results

* `finiteDimensional_and_finrank_cohomologyOverField_X₃_le`: if `Hⁿ(X, 𝓕₂)` and `Hⁿ⁺¹(X, 𝓕₁)`
  are finite-dimensional, then `Hⁿ(X, 𝓕₃)` is finite-dimensional and
  `hⁿ(X, 𝓕₃) ≤ hⁿ(X, 𝓕₂) + hⁿ⁺¹(X, 𝓕₁)`.

## Implementation notes

The statement is made over an arbitrary field `k`; complex schemes are the case `k = ℂ`.
Cohomology is `AlgebraicGeometry.cohomologyOverField k f 𝓕 i`, the `i`-th right derived functor
of global sections viewed as a `k`-vector space through the structure morphism `f : X ⟶ Spec k`.

## References

* [R. Hartshorne, *Algebraic Geometry*][Hartshorne], III.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Cohomology

/-- **A dimension bound from the long exact cohomology sequence.** For a scheme `X` over a field
`k`, a short exact sequence `0 → 𝓕₁ → 𝓕₂ → 𝓕₃ → 0` of `𝒪_X`-modules and `n : ℕ` such that
`Hⁿ(X, 𝓕₂)` and `Hⁿ⁺¹(X, 𝓕₁)` are finite-dimensional, `Hⁿ(X, 𝓕₃)` is finite-dimensional and
`hⁿ(X, 𝓕₃) ≤ hⁿ(X, 𝓕₂) + hⁿ⁺¹(X, 𝓕₁)`. -/
@[mmp "lem_nud_cohomology_dimension_bound"]
public theorem finiteDimensional_and_finrank_cohomologyOverField_X₃_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (n : ℕ) [FiniteDimensional k (cohomologyOverField k f S.X₂ n)]
    [FiniteDimensional k (cohomologyOverField k f S.X₁ (n + 1))] :
    FiniteDimensional k (cohomologyOverField k f S.X₃ n) ∧
      Module.finrank k (cohomologyOverField k f S.X₃ n) ≤
        Module.finrank k (cohomologyOverField k f S.X₂ n) +
          Module.finrank k (cohomologyOverField k f S.X₁ (n + 1)) :=
  MMP.Resolution.Bridges.finrank_cohomologyOverField_three_le k f hS n

end MMP.Cohomology
