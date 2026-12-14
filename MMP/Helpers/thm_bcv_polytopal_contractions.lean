module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas

/-!
Helpers of card `thm_bcv_polytopal_contractions`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_bcv_polytopal_contractions` is a card.
-/

@[expose] public section

namespace Helpers_thm_bcv_polytopal_contractions

open CategoryTheory AlgebraicGeometry
open scoped Pointwise
open MMP.Mori MMP.Flips




section Aux




/-- `0` is `ℝ`-Cartier. -/
theorem isCartierCombination_zero_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
theorem isCartierCombination_add_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]




end Aux

end Helpers_thm_bcv_polytopal_contractions
