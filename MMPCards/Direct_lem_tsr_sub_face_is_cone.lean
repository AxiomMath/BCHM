module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tsr_cone
public import MMP.Formalized.def_tsr_dual_cone

/-!
# The intersection of a cone with a supporting hyperplane is a cone

Let `τ ⊆ N_ℝ` be a strictly convex rational polyhedral cone and let `w ∈ τ^∨` lie in its dual
cone. Then `τ ∩ w^⊥` is again a strictly convex rational polyhedral cone: if
`τ = cone(u₁, …, uₛ)` with `uᵢ ∈ N`, then `τ ∩ w^⊥ = cone(uᵢ : ⟨w, uᵢ⟩ = 0)`, and `τ ∩ w^⊥ ⊆ τ`
inherits strict convexity from `τ`.

## Main results

* `MMP.PointedCone.IsRationalPolyhedral.isRationalPolyhedral_and_salient_inf_ker`: for a strictly
  convex rational polyhedral cone `τ ⊆ 𝕜 ⊗[R] N` and `w` in its dual cone, the pointed cone
  `τ ⊓ ker ⟨w, ·⟩` is strictly convex rational polyhedral.

## Implementation notes

The dual cone `τ^∨ ⊆ 𝕜 ⊗[R] M` is `MMP.dualConeBaseChange 𝕜 p.flip τ`, and the hyperplane
`w^⊥ = {u : ⟨w, u⟩ = 0}` is the kernel of the linear form `(MMP.pairingBaseChange 𝕜 p.flip).flip w`,
viewed as a pointed cone through `PointedCone.ofSubmodule`; the intersection `τ ∩ w^⊥` is the
infimum of pointed cones. The lattice `ℤ` and the reals `ℝ` are generalized to a commutative
semiring `R` and a linearly ordered field `𝕜`, and the pairing `p : M →ₗ[R] N →ₗ[R] R` is
arbitrary.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

public section

namespace MMP

/-- The intersection `τ ∩ w^⊥` of a strictly convex rational polyhedral cone `τ ⊆ 𝕜 ⊗[R] N` with
the hyperplane `w^⊥ = {u : ⟨w, u⟩ = 0}` of an element `w` of the dual cone `τ^∨` is a strictly
convex rational polyhedral cone. -/
@[mmp "lem_tsr_sub_face_is_cone"]
public theorem PointedCone.IsRationalPolyhedral.isRationalPolyhedral_and_salient_inf_ker
    {R 𝕜 M N : Type*} [CommSemiring R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    {w : 𝕜 ⊗[R] M} (hw : w ∈ dualConeBaseChange 𝕜 p.flip (τ : Set (𝕜 ⊗[R] N))) :
    PointedCone.IsRationalPolyhedral
        (τ ⊓ _root_.PointedCone.ofSubmodule (LinearMap.ker ((pairingBaseChange 𝕜 p.flip).flip w))) ∧
      ((τ ⊓ _root_.PointedCone.ofSubmodule
          (LinearMap.ker ((pairingBaseChange 𝕜 p.flip).flip w)) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient := by
  sorry

end MMP

end
