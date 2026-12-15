module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.OrderAlongDivisorOver
public import MMP.AlgebraicGeometry.Divisor.RationalLinearSystemOver

/-!
# The asymptotic order of an `ℝ`-divisor along a divisor over a smooth variety

Let `X` be a smooth variety over a field `k` with structure morphism `s_X : X ⟶ Spec k`, `L` an
`ℝ`-divisor on `X` and `E` a divisor over `X` (`Flips.SmoothProperDivisorOver`). The *asymptotic
order of `L` along `E`* is
`ord_E ‖L‖ = inf {ord_E(D) | D ∈ 𝔈(L)}`,
the infimum of the orders `ord_E(D)` (`Flips.SmoothProperDivisorOver.ord`) over the effective
`ℝ`-divisors `D ∼_ℚ L`, i.e. over the `ℚ`-linear system
`𝔈(L) = Mori.RDivisor.rationalLinearSystemOver s_X L`.

## Main definitions

* `Flips.SmoothProperDivisorOver.asymptoticOrder`: the asymptotic order `ord_E ‖L‖`.

## Implementation notes

[Lazarsfeld2004] assumes `𝔈(L) ≠ ∅` so that the infimum is a real number. Here the order takes
values in `[0, +∞]`: each `ord_E(D)` is embedded by `ENNReal.ofReal` (it is nonnegative for
`D ≥ 0`), and the infimum over the empty set is `+∞`. When `𝔈(L) ≠ ∅` the value is finite and
its real part is the real infimum. Smoothness of `X` is not needed to state the definition and is
not assumed.

For integral `X` the set `𝔈(L)` is the absolute `ℚ`-linear system
`Mori.RDivisor.rationalLinearSystem L`, by
`Mori.RDivisor.qLinearlyEquivalentOver_iff_qLinearlyEquivalent`, so this order agrees with
`Mori.DivisorOver.asymptoticOrder` along the underlying divisor over `X`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapters 9 and 11
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Flips.SmoothProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *asymptotic order* `ord_E ‖L‖ ∈ [0, +∞]` of an `ℝ`-divisor `L` on `X` along a divisor
`E` over `X`: the infimum of the orders `ord_E(D)` over the effective `ℝ`-divisors `D ∼_ℚ L` in
`L.rationalLinearSystemOver sX`, which is `+∞` when there is no such `D`. -/
@[mmp "def_ami_asymptotic_order"]
public noncomputable def asymptoticOrder (E : SmoothProperDivisorOver k sX)
    (L : MMP.Mori.RDivisor X) : ℝ≥0∞ :=
  ⨅ D ∈ L.rationalLinearSystemOver sX, ENNReal.ofReal (E.ord D)

end MMP.Flips.SmoothProperDivisorOver

end
