module

public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Numerical equivalence of `ℝ`-divisors over a base

For a proper morphism `π : X ⟶ U` from a normal variety, two `ℝ`-divisors `D, D'` on `X` are
*numerically equivalent over `U`*, `D ≡_U D'`, if `D - D'` is `ℝ`-Cartier and numerically
`π`-trivial. Neither `D` nor `D'` need be `ℝ`-Cartier.

## Main definitions

* `IsWeilNumericallyEquivalentOver`: `D ≡_U D'`.

## Implementation notes

`IsWeilNumericallyEquivalentOver π D D'` is `IsNumericallyTrivialOver` of `D - D'`, which
includes the condition that `D - D'` is `ℝ`-Cartier. `IsNumericallyEquivalentOver π D D'` is a
stronger predicate, which additionally requires both `D` and `D'` to be `ℝ`-Cartier.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.16.3
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable (k : Type u) [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X] {U : Scheme.{u}}

/-- `ℝ`-divisors `D, D'` on `X` are *numerically equivalent over `U`*, `D ≡_U D'`, for a proper
morphism `π : X ⟶ U` from a normal variety, if `D - D'` is `ℝ`-Cartier and numerically
`π`-trivial. -/
@[mmp "def_voc_numerical_equivalence_over"]
public abbrev IsWeilNumericallyEquivalentOver (π : X ⟶ U) (D D' : RDivisor X) : Prop :=
  IsNumericallyTrivialOver k sX π (D - D')

end MMP.Flips
