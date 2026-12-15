module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver

/-!
# The relative `ℚ`-linear system of an `ℝ`-divisor

Let `π : X ⟶ U` be a morphism from a normal scheme `X` and `L` an `ℝ`-divisor on `X`. The
*`ℚ`-linear system of `L` over `U`* is the set of effective `ℝ`-divisors `D ≥ 0` on `X` that are
`ℚ`-linearly equivalent to `L` over `U` in the sense of `RDivisor.QLinearlyEquivalentOver`. For a
smooth complex variety `X` and `π : X ⟶ Spec ℂ` this is the set of effective `ℚ`-linear
representatives of `L`.

## Main definitions

* `RDivisor.rationalLinearSystemOver`: the `ℚ`-linear system of `L` over `U`.
* `RDivisor.mem_rationalLinearSystemOver_iff`: membership characterisation.

## Implementation notes

Lazarsfeld [lazarsfeld2004] fixes a smooth complex variety `X` and the structure morphism
`X ⟶ Spec ℂ`. Neither smoothness nor the base is needed to state the definition, so it is given
for an arbitrary morphism `π : X ⟶ U` from a locally Noetherian, quasi-compact normal scheme, as
for `RDivisor.QLinearlyEquivalentOver`; Lazarsfeld's set is `rationalLinearSystemOver π L` with
`π : X ⟶ Spec ℂ`. Effectivity `D ≥ 0` is the coefficientwise order on `ℝ`-divisors.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *`ℚ`-linear system* of an `ℝ`-divisor `L` on `X` over `U` along `π : X ⟶ U`: the set
of effective `ℝ`-divisors `D ≥ 0` on `X` that are `ℚ`-linearly equivalent to `L` over `U`. -/
@[expose, mmp "def_ami_q_effective_representatives"]
public def rationalLinearSystemOver (π : X ⟶ U) (L : RDivisor X) : Set (RDivisor X) :=
  {D | 0 ≤ D ∧ QLinearlyEquivalentOver π D L}

/-- `D` lies in the `ℚ`-linear system of `L` over `U` iff `D ≥ 0` and `D` is `ℚ`-linearly
equivalent to `L` over `U`. -/
public theorem mem_rationalLinearSystemOver_iff {π : X ⟶ U} {L D : RDivisor X} :
    D ∈ rationalLinearSystemOver π L ↔ 0 ≤ D ∧ QLinearlyEquivalentOver π D L := Iff.rfl

end RDivisor

end MMP.Mori
