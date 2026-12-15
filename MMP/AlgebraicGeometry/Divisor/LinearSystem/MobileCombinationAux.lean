module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.ProjectiveBundle.VectorBundles

/-!
Helpers of card `lem_bpr_one`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bpr_one` is a card.
-/

@[expose] public section

namespace Helpers_lem_bpr_one

universe u

open CategoryTheory AlgebraicGeometry
open MonoidalCategory
variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

section Closure








end Closure

section Arithmetic


lemma exists_pos_nat_mul_int {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i ∈ s, ∃ z : ℤ, (m : ℚ) * q i = z := by
  refine ⟨∏ i ∈ s, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i hi => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) hi
  refine ⟨c * (q i).num, ?_⟩
  have h := Rat.mul_den_eq_num (q i)
  rw [hc]
  push_cast
  linear_combination (c : ℚ) * h









end Arithmetic

end Helpers_lem_bpr_one
