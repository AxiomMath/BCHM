module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor

/-!
# The order of a divisor along a divisor over a smooth variety

Let `X` be a smooth variety, `E` a divisor over `X` (`Flips.SmoothProperDivisorOver`), given by a
birational morphism `E.f : E.Y ⟶ X` and a prime divisor `E.E` on `E.Y`, and `D` an `ℝ`-divisor on
`X`. The *order of `D` along `E`* is the real number $\operatorname{ord}_E(D)$, the coefficient of
the prime divisor `E.E` in the pull-back of `D` along `E.f`. Since `X` is smooth, every divisor on
`X` is Cartier, so `D` is `ℝ`-Cartier and its pull-back along the dominant morphism `E.f` exists
and is unique.

## Main definitions

* `Flips.SmoothProperDivisorOver.ord`: the order $\operatorname{ord}_E(D)$ of an `ℝ`-divisor `D`
  on `X` along a divisor `E` over `X`.

## Implementation notes

The order is the order `Mori.DivisorOver.ord` along the underlying divisor over `X` in the sense
of Kollár–Mori (a `Flips.SmoothProperDivisorOver` extends `Flips.ProperDivisorOver`, which extends
`Mori.DivisorOver`). It is an `abbrev`, so every result about `Mori.DivisorOver.ord` applies to
it. As for `Mori.DivisorOver.ord`, $\operatorname{ord}_E(D)$ is `0` by convention when `D` has no
pull-back along `E.f`; this does not happen when `X` is smooth. The smoothness of `X` is not
needed to define the order and is not assumed.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapters 9 and 11
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.SmoothProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X]

/-- The *order* $\operatorname{ord}_E(D)$ of an `ℝ`-divisor `D` on `X` along a divisor `E` over
`X`: the coefficient of the prime divisor `E.E` in the pull-back of `D` along `E.f`. It is the
order `Mori.DivisorOver.ord` along the underlying divisor over `X`. -/
@[mmp "def_ami_order_divisor"]
public noncomputable abbrev ord (E : SmoothProperDivisorOver k sX) (D : MMP.Mori.RDivisor X) : ℝ :=
  E.toDivisorOver.ord D

end MMP.Flips.SmoothProperDivisorOver

end
