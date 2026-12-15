module
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus

/-!
# The stable fixed divisor of an `ℝ`-divisor over a base

Let $\pi : X \to U$ be a morphism from a normal variety $X$ and $D$ an $\mathbb{R}$-divisor on
$X$. Its stable base locus $\mathbf{B}(D/U)$ over $U$ is the intersection of the supports of the
effective $\mathbb{R}$-divisors that are $\mathbb{R}$-linearly equivalent to $D$ over $U$
(`RDivisor.stableBaseLocusOver`). The *stable fixed divisor* of $D$ over $U$ is the set of prime
divisors $P$ of $X$ with $P \subseteq \mathbf{B}(D/U)$; such a $P$ is said to be *contained in the
stable fixed divisor*.

## Main definitions

* `RDivisor.stableFixedDivisorOver`: the set of prime divisors contained in $\mathbf{B}(D/U)$.

## Implementation notes

A prime divisor `P` is regarded as a closed subset of `X` through the support of its ideal sheaf,
`P.idealSheaf.support`. Containment $P \subseteq \mathbf{B}(D/U)$ is the order of
`TopologicalSpace.Closeds X`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), Definition 3.5.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *stable fixed divisor* of an `ℝ`-divisor `D` on `X` over `U` along `π : X ⟶ U`: the set of
prime divisors `P` of `X` contained in the stable base locus `𝐁(D/U)`. -/
@[expose, mmp "def_voc_stable_fixed_divisor"]
public def stableFixedDivisorOver (π : X ⟶ U) (D : RDivisor X) : Set (PrimeDivisor X) :=
  {P | P.idealSheaf.support ≤ stableBaseLocusOver π D}

/-- A prime divisor `P` lies in the stable fixed divisor iff its support is contained in the
stable base locus `𝐁(D/U)`. -/
public theorem mem_stableFixedDivisorOver_iff {π : X ⟶ U} {D : RDivisor X} {P : PrimeDivisor X} :
    P ∈ stableFixedDivisorOver π D ↔ P.idealSheaf.support ≤ stableBaseLocusOver π D := Iff.rfl

end RDivisor

end MMP.Mori
