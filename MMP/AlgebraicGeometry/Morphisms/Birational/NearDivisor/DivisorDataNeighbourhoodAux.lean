module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas

/-!
Injectivity of integral divisors into ℝ-divisors, used to show divisor data fix a neighbourhood.
Used in `MMP/AlgebraicGeometry/Morphisms/Birational/NearDivisor/DivisorDataNeighbourhood.lean`.
-/

@[expose] public section

namespace MMP.DivisorDataNeighbourhood

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section ModelAux


/-- `toRDivisor` is injective. -/
theorem toRDivisor_injective_dn {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2



end ModelAux

section Different











end Different

end MMP.DivisorDataNeighbourhood
