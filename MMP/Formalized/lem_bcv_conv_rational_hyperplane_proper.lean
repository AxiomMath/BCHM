module
public import Mathlib.Data.Matrix.Mul
public import MMP.Attr

/-!
# A hyperplane is a proper subset

Over a semiring, the set of vectors satisfying one linear equation with a nonzero coefficient
vector is a proper subset of the finite-dimensional coordinate space.

## Main results

* `setOf_dotProduct_eq_ne_univ`: an affine hyperplane with nonzero normal vector is not the whole
  space.
-/

namespace MMP.BCHM

/-- A hyperplane `{x | b ⬝ᵥ x = c}` with nonzero normal vector `b` is a proper subset of `R^ι`. -/
@[mmp "lem_bcv_conv_rational_hyperplane_proper"]
public theorem setOf_dotProduct_eq_ne_univ {R ι : Type*} [Semiring R] [Fintype ι] {b : ι → R}
    (hb : b ≠ 0) (c : R) : {x : ι → R | b ⬝ᵥ x = c} ≠ Set.univ := by
  classical
  intro h
  have hx (x : ι → R) : b ⬝ᵥ x = c := (Set.ext_iff.mp h x).mpr trivial
  have hc : c = 0 := by rw [← hx 0, dotProduct_zero]
  apply hb
  funext i
  have := hx (Pi.single i 1)
  rw [hc, dotProduct_single, mul_one] at this
  simpa using this

end MMP.BCHM
