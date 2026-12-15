module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
Supports of sums of ℝ-divisors, used for an ample decomposition across a step of the program.
Used in `MMP/AlgebraicGeometry/MMP/ScalingProgram/StepAmpleDecomposition.lean`.
-/

@[expose] public section

namespace MMP.StepAmpleDecomposition

open CategoryTheory AlgebraicGeometry
open MMP.Mori




section Aux

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]






theorem notMem_supp_add' {D E : RDivisor X} {ζ : X} (hD : ζ ∉ (D.supp : Set X))
    (hE : ζ ∉ (E.supp : Set X)) : ζ ∉ ((D + E).supp : Set X) := by
  intro h
  obtain ⟨P, hP, hζP⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [DivisorWithCoeffs.coeff_add] at hP
  have hP' : D.coeff P ≠ 0 ∨ E.coeff P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (by rw [hcon.1, hcon.2, add_zero])
  rcases hP' with h' | h'
  · exact hD (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)
  · exact hE (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)

end Aux

end MMP.StepAmpleDecomposition
