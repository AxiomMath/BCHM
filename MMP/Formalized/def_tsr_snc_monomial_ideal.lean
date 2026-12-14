module
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Monomial ideals of a family of prime divisors

Let $X$ be a scheme, let $(D_i)_{i \in I}$ be a finite family of prime divisors on $X$ with ideal
sheaves $\mathcal{I}_{D_i}$, and let $A \subseteq \mathbb{N}^I$ be a finite set of exponent
vectors. The *monomial ideal* of $A$ is the ideal sheaf
$\mathcal{I}_A = \sum_{a \in A} \prod_{i \in I} \mathcal{I}_{D_i}^{a_i} \subseteq \mathcal{O}_X$.
When $X$ is a smooth variety and $D = \sum_{i \in I} D_i$ is a reduced simple normal crossings
divisor on $X$ with components $D_i$, the ideal sheaves $\mathcal{I}_A$ are the monomial ideals of
the pair $(X, D)$.

## Main definitions

* `monomialIdealSheaf`: for a finite family `D : ι → Mori.PrimeDivisor X` of prime divisors and a
  finite set `A` of exponent vectors `a : ι → ℕ`, the ideal sheaf
  $\sum_{a \in A} \prod_i \mathcal{I}_{D_i}^{a_i}$.

## Implementation notes

Ideal sheaves form the idempotent commutative semiring `X.IdealSheafData`, in which the sum is the
supremum and the product is the product of ideal sheaves; `monomialIdealSheaf` is a finite sum of
finite products in `X.IdealSheafData`. It is defined for any finite family of prime divisors on any
scheme, so neither smoothness, nor the simple normal crossings condition, nor nonemptiness of `A`
is assumed: for `A = ∅`, `monomialIdealSheaf D A` is the zero ideal sheaf. The index set $I$ is a
finite type `ι`, the family is `D : ι → Mori.PrimeDivisor X`, and $\mathbb{N}^I$ is `ι → ℕ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace MMP

/-- The *monomial ideal* $\sum_{a \in A} \prod_i \mathcal{I}_{D_i}^{a_i}$ of a finite set `A` of
exponent vectors `a : ι → ℕ`, for a finite family `D : ι → Mori.PrimeDivisor X` of prime divisors
with ideal sheaves $\mathcal{I}_{D_i}$. -/
@[mmp "def_tsr_snc_monomial_ideal"]
public noncomputable abbrev monomialIdealSheaf {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    (D : ι → Mori.PrimeDivisor X) (A : Finset (ι → ℕ)) : X.IdealSheafData :=
  ∑ a ∈ A, ∏ i, (D i).idealSheaf ^ a i

end MMP

end
