module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
Clearing denominators of finitely many rationals, used to show that ample divisors have
asymptotic order zero (`AmpleZero.lean`).
-/

@[expose] public section

namespace MMP.AmpleAsymptoticOrderZero

open CategoryTheory AlgebraicGeometry



section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

include sX




end Aux

theorem exists_nat_pos_mul_rat_eq_int {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * q i = z := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨c * (q i).num, ?_⟩
  have := Rat.mul_den_eq_num (q i)
  rw [hc]
  push_cast
  linear_combination (c : ℚ) * this

end MMP.AmpleAsymptoticOrderZero
