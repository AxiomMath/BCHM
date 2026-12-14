module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bfm_polytope_star`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_polytope_star` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_polytope_star



/-- The linear part of a rational affine function. -/
noncomputable def linPart {r : ℕ} (f : (Fin r → ℚ) × ℚ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, (f.1 j : ℝ) * v j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring



end Helpers_lem_bfm_polytope_star
