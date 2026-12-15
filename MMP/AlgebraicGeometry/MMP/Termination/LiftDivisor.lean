module
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform

/-!
# Lifting an `ℝ`-divisor along a birational contraction

Let `τ` be a birational contraction from `S` to `T`, `Θ` an `ℝ`-divisor on `S` and `Ψ` an
`ℝ`-divisor on `T`. Every prime divisor `Q` of `S` is either sent by `τ` to a prime divisor `P` of
`T`, its birational transform, or is contracted by `τ`. The `ℝ`-divisor `liftDivisor τ Θ Ψ` on `S`
has coefficient `Ψ.coeff P` at a prime divisor `Q` with transform `P`, and `Θ.coeff Q` at a prime
divisor `Q` which is contracted. Thus it lifts `Ψ` to `S` along the non-contracted prime divisors
and agrees with `Θ` on the `τ`-exceptional ones.

## Main definitions

* `BCHM.RationalMap.liftDivisor`: the lift of an `ℝ`-divisor `Ψ` on `T` to `S` along `τ`, with
  coefficients taken from `Θ` on the prime divisors contracted by `τ`.

## Implementation notes

The transform of prime divisors is `Mori.RationalMap.transformPrimeDivisor`, which takes the value
`none` exactly when `Q` is contracted. `liftDivisor` is defined for an arbitrary rational map
`τ` of schemes. Its coefficient function on prime divisors of `S` has finite support whenever `τ`
is a birational map of varieties: a prime divisor `Q` with transform `P` is then a component of
the preimage of `P` under a representative of `τ`, so each prime divisor of `T` is the transform of
only finitely many prime divisors of `S`. For a general rational map the support can be infinite
(the map `(x, y) ↦ (x, 0)` of the affine plane sends every line `y = c` onto the line `y = 0`); in
that case `liftDivisor` returns `0`. In particular, for a birational contraction
(`BCHM.RationalMap.IsBirationalContractionOver`) the coefficient of `liftDivisor τ Θ Ψ` at `Q`
is `Ψ.coeff P` if `Q` has transform `P`, and `Θ.coeff Q` if `Q` is contracted.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public noncomputable section

open AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

variable {S T : Scheme.{u}}

open Classical in
/-- The `ℝ`-divisor on `S` determined by a rational map `τ : S ⤏ T`, an `ℝ`-divisor `Θ` on `S`
and an `ℝ`-divisor `Ψ` on `T`: its coefficient at a prime divisor `Q` of `S` is the coefficient
of `Ψ` at `τ_* Q` if `τ_* Q ≠ 0`, and the coefficient of `Θ` at `Q` if `τ_* Q = 0`. (If these
coefficients are nonzero at infinitely many `Q`, which does not happen for birational maps of
varieties, it is `0` by convention.) -/
@[mmp "def_bsl_xi"]
public def liftDivisor (τ : S.RationalMap T) (Θ : Mori.RDivisor S) (Ψ : Mori.RDivisor T) :
    Mori.RDivisor S :=
  if h : (Function.support fun Q : Mori.PrimeDivisor S =>
      (Mori.RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff).Finite then
    Finsupp.ofSupportFinite
      (fun Q => (Mori.RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff) h
  else 0

end MMP.BCHM.RationalMap

end
