module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver

/-!
# The stable base locus of an `ℝ`-divisor over a base

Consider a morphism of schemes $\pi : X \to U$, where $X$ is normal, and an $\mathbb{R}$-divisor
$D$ on $X$. Write $|D/U|_{\mathbb{R}}$ for the set of effective $\mathbb{R}$-divisors $C$ on $X$
that are $\mathbb{R}$-linearly equivalent to $D$ over $U$, and $\operatorname{Supp} C$ for the
support of $C$, the union of the prime divisors with nonzero coefficient in $C$. The *stable base
locus* of $D$ over $U$ is the closed subset
$$\mathbf{B}(D/U) = \bigcap_{C \in |D/U|_{\mathbb{R}}} \operatorname{Supp} C \subseteq X,$$
with $\mathbf{B}(D/U) = X$ when $|D/U|_{\mathbb{R}}$ is empty.

## Main definitions

* `Mori.RDivisor.stableBaseLocusOver`: the stable base locus $\mathbf{B}(D/U)$.

## Main results

* `Mori.RDivisor.stableBaseLocusOver_le_supp`: the stable base locus lies in the support of every
  member of the real linear system.
* `Mori.RDivisor.le_stableBaseLocusOver_iff`: the universal property of the stable base locus.

## Implementation notes

The stable base locus is the infimum, in the complete lattice `TopologicalSpace.Closeds X`, of
the supports `Mori.DivisorWithCoeffs.supp C` of the members `C` of
`Mori.RDivisor.realLinearSystemOver π D`. Infima of closed sets are intersections, and the
infimum of the empty family is the top element $X$, so the convention for an empty real linear
system needs no case split.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.5.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *stable base locus* `𝐁(D/U)` of an `ℝ`-divisor `D` on `X` over `U` along `π : X ⟶ U`:
the intersection of the supports of all effective `ℝ`-divisors `C ∼_{ℝ,U} D`, and all of `X` when
there is no such `C`. -/
@[expose, mmp "def_voc_stable_base_locus"]
public def stableBaseLocusOver (π : X ⟶ U) (D : RDivisor X) : Closeds X :=
  ⨅ C ∈ realLinearSystemOver π D, DivisorWithCoeffs.supp C

/-- The stable base locus is contained in the support of every member of the real linear system. -/
public theorem stableBaseLocusOver_le_supp {π : X ⟶ U} {D C : RDivisor X}
    (hC : C ∈ realLinearSystemOver π D) :
    stableBaseLocusOver π D ≤ DivisorWithCoeffs.supp C :=
  iInf₂_le C hC

/-- A closed set lies in the stable base locus iff it lies in the support of every member of the
real linear system. -/
public theorem le_stableBaseLocusOver_iff {π : X ⟶ U} {D : RDivisor X} {Z : Closeds X} :
    Z ≤ stableBaseLocusOver π D ↔ ∀ C ∈ realLinearSystemOver π D, Z ≤ DivisorWithCoeffs.supp C :=
  le_iInf₂_iff

end RDivisor

end MMP.Mori
