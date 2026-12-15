module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Positivity.RoundDownAlgebraFiniteType
public import MMP.AlgebraicGeometry.Morphisms.Separated

/-!
Round-down of a natural multiple of a `ℚ`-divisor as an `ℝ`-divisor, used for finite generation over
a projective base (`MMP/AlgebraicGeometry/MMP/FiniteGeneration/ProjectiveBase.lean`).
-/

@[expose] public section

namespace MMP.FiniteGenerationProjectiveBase

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux



/-- Rounding down `m` times a `ℚ`-divisor, computed with rational or real coefficients. -/
theorem roundDown_nsmul_toRDivisor {Y : Scheme.{0}} (M : QDivisor Y) (m : ℕ) :
    DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M) =
      DivisorWithCoeffs.roundDown ((m : ℚ) • M) := by
  apply Finsupp.ext
  intro E
  change (DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M)).coeff E =
    (DivisorWithCoeffs.roundDown ((m : ℚ) • M)).coeff E
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_roundDown]
  have : (m • QDivisor.toRDivisor M).coeff E = (((m : ℚ) • M).coeff E : ℝ) := by
    simp [QDivisor.coeff_toRDivisor, nsmul_eq_mul]
  rw [this]
  exact Rat.floor_cast _


end Aux

end MMP.FiniteGenerationProjectiveBase
