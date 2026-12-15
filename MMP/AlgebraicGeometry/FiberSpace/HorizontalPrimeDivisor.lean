module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Horizontal and vertical prime divisors

Let `π : X ⟶ U` be a morphism of schemes. A prime divisor `P` of `X` is *horizontal* over `U`
if its image `π(P)` is dense in `U`, and *vertical* otherwise. When `U` is irreducible (for
instance a variety), `P` is horizontal exactly when `π` maps the generic point of `P` to the
generic point of `U`, that is, when `P` dominates `U`.

## Main definitions

* `Mori.PrimeDivisor.IsHorizontal`: the prime divisor `P` is horizontal over `U`; a prime divisor
  is vertical when it is not horizontal.

## Implementation notes

In [BCHM], `π` is a dominant morphism of complex varieties. Density of `π(P)` makes sense for
any morphism of schemes, so neither dominance nor the variety hypotheses are part of the
definition. Verticality is the negation `¬ P.IsHorizontal π` and is not given a separate name.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

variable {X U : Scheme.{u}}

/-- A prime divisor `P` of `X` is *horizontal* over `U` with respect to `π : X ⟶ U` if its image
`π(P)` is dense in `U`. It is *vertical* over `U` when it is not horizontal. -/
@[expose, mmp "def_bpr_horizontal"]
public def IsHorizontal (π : X ⟶ U) (P : PrimeDivisor X) : Prop :=
  Dense (π '' (P.support : Set X))

end MMP.Mori.PrimeDivisor
