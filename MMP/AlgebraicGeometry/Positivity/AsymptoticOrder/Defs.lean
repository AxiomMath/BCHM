module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystem

/-!
# The asymptotic order of an `ℝ`-divisor along a divisor over a variety

Let `k` be a field, `X` a locally Noetherian, quasi-compact, normal scheme over `k`, `D` an
`ℝ`-divisor on `X` and `(Y, f, E)` a divisor over `X` (`Mori.DivisorOver`): a birational morphism
`f : Y ⟶ X` from a normal variety `Y` over `k` together with a prime divisor `E` of `Y`. Let
`|D|_ℚ` (`Mori.RDivisor.rationalLinearSystem`) be the set of effective `ℝ`-divisors on `X` that are
`ℚ`-linearly equivalent to `D`, and `ord_E(D')` (`Mori.DivisorOver.ord`) the order of an
`ℝ`-divisor `D'` along `E`. The *asymptotic order* of `D` along `E` is
`o_E(D) = inf {ord_E(D') | D' ∈ |D|_ℚ} ∈ [0, +∞]`. The infimum of the empty set is `+∞`, so
`o_E(D) = ∞` when `|D|_ℚ` is empty. When `X` is a normal variety over `k` and `Γ` is a prime
divisor of `X`, `o_Γ(D)` is the asymptotic order along the divisor `(X, 𝟙_X, Γ)` over `X`,
`Mori.DivisorOver.ofPrimeDivisor`.

## Main definitions

* `Mori.DivisorOver.asymptoticOrder`: the asymptotic order `o_E(D)`.

## Implementation notes

The asymptotic order takes values in `ℝ≥0∞ = [0, +∞]`, and each `ord_E(D')` enters through
`ENNReal.ofReal`. Every `D' ∈ |D|_ℚ` is effective, so `ord_E(D')` is nonnegative and
`ENNReal.ofReal` loses nothing on `|D|_ℚ`.

The definition requires `X` only to be locally Noetherian, quasi-compact and normal over `k`, not
a normal variety, and does not require the birational morphism `f : Y ⟶ X` of a term of
`Mori.DivisorOver` to be proper.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
-/

@[expose] noncomputable section

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *asymptotic order* `o_E(D) = inf {ord_E(D') | D' ∈ |D|_ℚ} ∈ [0, +∞]` of an `ℝ`-divisor
`D` on `X` along a divisor `E` over `X`: the infimum of the orders `ord_E(D')` over the effective
`ℝ`-divisors `D' ∼_ℚ D`, which is `+∞` when there is no such `D'`. -/
@[mmp "def_nak_asymptotic_order"]
public def asymptoticOrder (E : DivisorOver k sX) (D : RDivisor X) : ℝ≥0∞ :=
  ⨅ D' ∈ D.rationalLinearSystem, ENNReal.ofReal (E.ord D')

end MMP.Mori.DivisorOver

end
