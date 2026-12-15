module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# The real linear system of an `ℝ`-divisor over a base

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a variety `U` and `D` an
`ℝ`-divisor on `X`. The *real linear system* of `D` over `U` is the set
`|D/U|_ℝ = {C | C ≥ 0, C ∼_{ℝ,U} D}` of effective `ℝ`-divisors on `X` that are `ℝ`-linearly
equivalent to `D` over `U`.

## Main definitions

* `RDivisor.realLinearSystemOver`: the real linear system `|D/U|_ℝ`.
* `RDivisor.mem_realLinearSystemOver_iff`: membership characterisation.

## Implementation notes

The variety `X` is a locally Noetherian, quasi-compact normal scheme and `U` is an arbitrary
scheme. The projectivity of `π` (`IsGrothendieckProjective π`) is not needed to state the
definition, so it is not assumed. Effectivity `C ≥ 0` is the coefficientwise order on
`ℝ`-divisors, i.e. every coefficient of `C` is nonnegative.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *real linear system* `|D/U|_ℝ` of an `ℝ`-divisor `D` on `X` over `U` along
`π : X ⟶ U`: the set of effective `ℝ`-divisors `C ≥ 0` on `X` with `C ∼_{ℝ,U} D`. -/
@[expose, mmp "def_voc_real_linear_system"]
public def realLinearSystemOver (π : X ⟶ U) (D : RDivisor X) : Set (RDivisor X) :=
  {C | 0 ≤ C ∧ RLinearlyEquivalentOver π C D}

/-- `C` lies in the real linear system `|D/U|_ℝ` iff `C ≥ 0` and `C ∼_{ℝ,U} D`. -/
public theorem mem_realLinearSystemOver_iff {π : X ⟶ U} {D C : RDivisor X} :
    C ∈ realLinearSystemOver π D ↔ 0 ≤ C ∧ RLinearlyEquivalentOver π C D := Iff.rfl

end RDivisor

end MMP.Mori
