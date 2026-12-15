module

public import Mathlib
public import MMP.Attr

/-!
The real linear part of a rational affine form, used to study rays from a point of a rational
polytope (`Rays.lean`).
-/

@[expose] public section

namespace MMP.RationalPolytopeRays



/-- The linear part of a rational affine function. -/
noncomputable def linPart {r : ℕ} (f : (Fin r → ℚ) × ℚ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, (f.1 j : ℝ) * v j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring



end MMP.RationalPolytopeRays
