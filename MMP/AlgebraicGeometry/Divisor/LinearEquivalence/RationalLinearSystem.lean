module
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence

/-!
# The `ℚ`-linear system of an `ℝ`-divisor

Let `X` be a normal variety and `D` an `ℝ`-divisor on `X`. The *`ℚ`-linear system* of `D` is
the set `|D|_ℚ = {D' | D' ≥ 0, D' ∼_ℚ D}` of effective `ℝ`-divisors on `X` that are
`ℚ`-linearly equivalent to `D`.

## Main definitions

* `Mori.RDivisor.rationalLinearSystem`: the set `|D|_ℚ`.

## Implementation notes

The variety `X` is modelled as a locally Noetherian, quasi-compact normal scheme. Effectivity
`D' ≥ 0` is the coefficientwise order on `ℝ`-divisors, i.e. every coefficient of `D'` is
nonnegative, and `D' ∼_ℚ D` is `Mori.RDivisor.QLinearlyEquivalent`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14, Mathematical Society of
  Japan, 2004
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *`ℚ`-linear system* `|D|_ℚ` of an `ℝ`-divisor `D` on `X`: the set of effective
`ℝ`-divisors `D' ≥ 0` on `X` with `D' ∼_ℚ D`. -/
@[expose, mmp "def_nak_q_effective_representatives"]
public def rationalLinearSystem (D : RDivisor X) : Set (RDivisor X) :=
  {D' | 0 ≤ D' ∧ D'.QLinearlyEquivalent D}

/-- `D'` lies in the `ℚ`-linear system of `D` iff it is effective and `ℚ`-linearly equivalent
to `D`. -/
@[simp]
public theorem mem_rationalLinearSystem_iff {D D' : RDivisor X} :
    D' ∈ D.rationalLinearSystem ↔ 0 ≤ D' ∧ D'.QLinearlyEquivalent D := Iff.rfl

end RDivisor

end MMP.Mori
