module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
Injectivity of integral divisors into ℝ-divisors, used for klt adjunction boundaries of a plt datum.
Used in `MMP/AlgebraicGeometry/MMP/Nonvanishing/PltDatum/KltLimit.lean`.
-/

@[expose] public section

namespace MMP.PltDatumKltLimit

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral
open MMP.Mori MMP.Flips


attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral




/-- `toRDivisor` is injective. -/
theorem toRDivisor_injective_aux {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2


end MMP.PltDatumKltLimit
