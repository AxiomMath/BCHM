module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
Common denominators of finitely many rationals, used for the existence and uniqueness of the
restriction of an `ℝ`-Cartier divisor (`Restriction/ExistsUnique.lean`).
-/

@[expose] public section

namespace MMP.DivisorRestrictionExistsUnique

universe u

open CategoryTheory AlgebraicGeometry




section Aux

/-- A common denominator for finitely many rational numbers. -/
theorem exists_common_den {ι : Type*} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ l, ∃ m : ℤ, (N : ℚ) * y l = m := by
  classical
  refine ⟨∏ l, (y l).den, Finset.prod_pos fun l _ => (y l).den_pos, fun l => ?_⟩
  obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun l => (y l).den) (Finset.mem_univ l)
  refine ⟨M * (y l).num, ?_⟩
  rw [hM]
  push_cast
  rw [mul_assoc, ← Rat.den_mul_eq_num]
  push_cast
  ring


variable {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]



variable (j : S ⟶ X)








end Aux

end MMP.DivisorRestrictionExistsUnique
