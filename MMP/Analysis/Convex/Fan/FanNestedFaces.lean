module
public import MMP.Analysis.Convex.Fan.Defs

/-!
# Nested cones of a fan

In a fan of pointed cones, any cone of the fan that is contained in another cone of the fan is an
exposed face of that cone.

## Main results

* `IsFan.isExposedFaceOf_of_le`: a cone of a fan contained in another cone of the fan is an exposed
  face of it.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.1
-/

open TensorProduct

public section

namespace MMP

/-- If `F` and `τ` are cones of a fan `S` with `F ≤ τ`, then `F` is an exposed face of `τ`. -/
@[mmp "lem_tsr_res_star_apex"]
public theorem IsFan.isExposedFaceOf_of_le {R 𝕜 M N : Type*} [CommRing R] [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : M →ₗ[R] N →ₗ[R] R}
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[R] N))} (hS : IsFan p S)
    {F τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hF : F ∈ S) (hτ : τ ∈ S) (hFτ : F ≤ τ) :
    PointedCone.IsExposedFaceOf p F τ := by
  have h := hS.isExposedFaceOf_inf_left τ hτ F hF
  rwa [inf_eq_right.mpr hFτ] at h

end MMP

end
