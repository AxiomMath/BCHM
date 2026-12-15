module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Log canonical boundaries with relatively nef log canonical divisor

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `V` an affine
subspace of the space of Weil `ℝ`-divisors on `X` and `A ≥ 0` an `ℝ`-divisor on `X`. Write
`𝓛_A(V)` for the set of divisors `Δ ∈ A + V` such that `(X, Δ)` is log canonical, and
`𝓝_{A,π}(V) = {Δ ∈ 𝓛_A(V) : K_X + Δ is nef over U}` for the set of those `Δ ∈ 𝓛_A(V)` whose log
canonical divisor `K_X + Δ` is nef over `U`.

## Main definitions

* `BCHM.nefBoundaries`: the set `𝓝_{A,π}(V)`.

## Implementation notes

The set `𝓛_A(V)` is `BCHM.logCanonicalBoundaries`, taken with respect to a fixed canonical
divisor `K` of `X` and the dimension `n` of `X`, which are explicit arguments. Nefness over `U` is
`Flips.IsRelativelyNef k sX π`. The hypotheses that `π` is projective, that `X` and `U` are
quasi-projective, that `V` is an affine subspace and that `A` is effective are not imposed by
`BCHM.nefBoundaries`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The set `𝓝_{A,π}(V) = {Δ ∈ 𝓛_A(V) : K_X + Δ is nef over U}` of log canonical boundaries
`Δ ∈ A + V` whose log canonical divisor `K + Δ` is nef along `π : X ⟶ U`, log canonicity being
taken with respect to the canonical divisor `K` of `X` of dimension `n`. -/
@[mmp "def_bcv_cones_nef"]
public def nefBoundaries {k : Type u} [Field k] {X U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (n : ℕ) (K : Divisor X) (π : X ⟶ U) (A : RDivisor X)
    (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ logCanonicalBoundaries sX n K A V | IsRelativelyNef k sX π (Divisor.toRDivisor K + Δ)}

end MMP.BCHM

end
