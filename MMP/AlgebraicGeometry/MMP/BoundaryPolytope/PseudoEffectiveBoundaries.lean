module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver

/-!
# Log canonical boundaries with pseudo-effective log canonical divisor

This file defines the set `𝓔_{A,π}(V)` of log canonical boundaries `Δ ∈ 𝓛_A(V)` whose log
canonical divisor `K_X + Δ` is pseudo-effective over `U`. Here `π : X ⟶ U` is a projective
morphism of normal quasi-projective varieties, `V` is an affine subspace of the space of Weil
`ℝ`-divisors on `X`, `A ≥ 0` is an `ℝ`-divisor on `X`, and
`𝓛_A(V) = {Δ = A + B : B ∈ V, B ≥ 0, (X, Δ) is log canonical}`.

## Main definitions

* `BCHM.pseudoEffectiveBoundaries`: the set `𝓔_{A,π}(V)`.

## Implementation notes

The set `𝓛_A(V)` is `BCHM.logCanonicalBoundaries`, taken with respect to a fixed canonical divisor
`K` of `X` of dimension `n`, which are explicit arguments. Pseudo-effectivity over `U` is
`Mori.RDivisor.IsPseudoEffectiveOver π`, which contains the projectivity of `π`. The other
hypotheses of [BCHM] (`X` and `U` quasi-projective, `V` an affine subspace, `A` effective) only
describe the setting and are not imposed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The set `𝓔_{A,π}(V) = {Δ ∈ 𝓛_A(V) : K_X + Δ is pseudo-effective over U}` of log canonical
boundaries `Δ ∈ A + V` whose log canonical divisor `K + Δ` is pseudo-effective along `π : X ⟶ U`,
log canonicity being taken with respect to the canonical divisor `K` of `X` of dimension `n`. -/
@[mmp "def_bcv_cones_pseff"]
public def pseudoEffectiveBoundaries {k : Type u} [Field k] {X U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (n : ℕ) (K : Divisor X) (π : X ⟶ U) (A : RDivisor X)
    (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ logCanonicalBoundaries sX n K A V | (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π}

/-- `Δ` lies in `pseudoEffectiveBoundaries` iff it is a log canonical boundary and `K + Δ` is
pseudo-effective over `U`. -/
@[simp]
public theorem mem_pseudoEffectiveBoundaries_iff {k : Type u} [Field k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {π : X ⟶ U} {A : RDivisor X}
    {V : Set (RDivisor X)} {Δ : RDivisor X} :
    Δ ∈ pseudoEffectiveBoundaries sX n K π A V ↔
      Δ ∈ logCanonicalBoundaries sX n K A V ∧
        (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π :=
  Iff.rfl

end MMP.BCHM

end
