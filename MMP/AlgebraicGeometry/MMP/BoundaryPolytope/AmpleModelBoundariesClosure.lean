module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.AmpleModelBoundaries

/-!
# The closure of the set of boundaries with a given ample model

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `V` a
finite-dimensional affine subspace of the space of Weil `ℝ`-divisors on `X`, `A ≥ 0` an
`ℝ`-divisor on `X`, and `ψ : X ⤏ Z` a rational map over `U` to a normal variety `Z` projective
over `U`. Then `𝓐̄_{ψ,A,π}(V)` is the closure of `𝓐_{ψ,A,π}(V)` in the finite-dimensional real
affine space `V_A = A + V`.

## Main definitions

* `closureAmpleModelBoundaries`: the set `𝓐̄_{ψ,A,π}(V)`.

## Implementation notes

The translate `V_A` is Mathlib's pointwise `A +ᵥ V` (`Set.vaddSet`), and `𝓐_{ψ,A,π}(V)` is
`ampleModelBoundaries`. An `ℝ`-divisor is a finitely supported function on prime divisors, and
the closure is taken for the topology of coefficientwise convergence, that is, the topology
induced by the product topology on `PrimeDivisor X → ℝ`: a divisor `Δ` lies in the closure when
`Δ ∈ A +ᵥ V` and its coefficient function lies in the closure of the coefficient functions of
`𝓐_{ψ,A,π}(V)`. This is the closure in `V_A` for the subspace topology. When `V` is a
finite-dimensional affine subspace, `V_A` is a finite-dimensional affine subspace of the
Hausdorff topological vector space `PrimeDivisor X → ℝ`, so this subspace topology is the
canonical (euclidean) topology of `V_A` and the definition agrees with [BCHM, Definition 1.1.4].
The definition makes sense for every set `V`, so finite-dimensionality is not imposed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 1.1.4][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The closure `𝓐̄_{ψ,A,π}(V)` of `𝓐_{ψ,A,π}(V) = ampleModelBoundaries sX sZ n K π πZ ψ A V`
in the affine space `V_A = A +ᵥ V`, for the topology of coefficientwise convergence of
`ℝ`-divisors (which on a finite-dimensional `V_A` is its euclidean topology). -/
@[mmp "def_bcv_cones_ample_closure"]
public def closureAmpleModelBoundaries {k : Type u} [Field k] {X Z U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    (sZ : Z ⟶ Spec (.of k)) (n : ℕ) (K : Divisor X) (π : X ⟶ U) (πZ : Z ⟶ U)
    (ψ : X.RationalMap Z) (A : RDivisor X) (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ A +ᵥ V | (⇑Δ : Mori.PrimeDivisor X → ℝ) ∈
    closure ((fun D : RDivisor X => (⇑D : Mori.PrimeDivisor X → ℝ)) ''
      ampleModelBoundaries sX sZ n K π πZ ψ A V)}

end MMP.BCHM

end
