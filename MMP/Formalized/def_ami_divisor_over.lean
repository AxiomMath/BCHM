module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# Divisors over a smooth variety

Let `X` be a variety over a field `k` with structure morphism `sX`. A *divisor over `X`* is a
triple `(Y, f, E)` consisting of a smooth variety `Y` over `k`, a proper birational morphism
`f : Y ⟶ X` of `k`-schemes (the structure morphism of `Y` is `f ≫ sX`) and a prime divisor
`E ⊆ Y`. One usually writes `E` for the triple. Since a smooth variety is normal, such a triple is
in particular a `ProperDivisorOver`, and it inherits from it its valuation `ord_E` of `k(X)` and
its centre on `X`.

## Main definitions

* `SmoothProperDivisorOver`: a divisor `(Y, f, E)` over `X` with `Y` a smooth variety and `f`
  proper and birational.

## Implementation notes

The structure extends `ProperDivisorOver`, so that the valuation, the centre and the order of a
divisor along `E` apply to it through `toProperDivisorOver`; the normality of `Y` recorded there is
implied by the smoothness field `isSmoothVariety`.

The smoothness of `X` plays no role in the definition and is not assumed; it is a hypothesis of
the results that use divisors over `X`. The base field is an arbitrary field `k`; [Lazarsfeld2004]
works over `ℂ`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapters 9 and 11
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

variable (k : Type u) [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- A *divisor over* a variety `X` over `k`: a triple `(Y, f, E)` with `Y` a smooth variety over
`k` (with structure morphism `f ≫ sX`), `f : Y ⟶ X` a proper birational morphism and `E ⊆ Y` a
prime divisor. It is a `ProperDivisorOver` whose model `Y` is smooth. -/
@[mmp "def_ami_divisor_over"]
public structure SmoothProperDivisorOver extends ProperDivisorOver k sX where
  /-- `Y`, with structure morphism `f ≫ sX`, is a smooth variety over `k`. -/
  isSmoothVariety : IsSmoothVariety k (f ≫ sX)

end MMP.Flips

end
