module
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# Product cones

Let `N₁, N₂` be lattices, and identify `(N₁ ⊕ N₂)_ℝ` with `(N₁)_ℝ ⊕ (N₂)_ℝ`. For cones
`σᵢ ⊆ (Nᵢ)_ℝ` the *product cone* is `σ₁ × σ₂ = {(u₁, u₂) : u₁ ∈ σ₁, u₂ ∈ σ₂} ⊆ (N₁ ⊕ N₂)_ℝ`. It is
again a cone: if `σᵢ = cone(Sᵢ)` then `σ₁ × σ₂ = cone((S₁ × {0}) ∪ ({0} × S₂))`, and
`(σ₁ × σ₂) ∩ -(σ₁ × σ₂) = (σ₁ ∩ -σ₁) × (σ₂ ∩ -σ₂) = {0}`.

## Main definitions

* `PointedCone.prodBaseChange`: for pointed cones `σ₁ ⊆ 𝕜 ⊗[R] L₁` and `σ₂ ⊆ 𝕜 ⊗[R] L₂`, the
  product cone in `𝕜 ⊗[R] (L₁ × L₂)`.

## Implementation notes

The vector space `(N₁ ⊕ N₂)_ℝ` is the base change `ℝ ⊗[ℤ] (N₁ × N₂)`, so that a product cone can
be rational polyhedral in the sense of `PointedCone.IsRationalPolyhedral` for the lattice
`N₁ × N₂`. The identification `(N₁ ⊕ N₂)_ℝ ≅ (N₁)_ℝ ⊕ (N₂)_ℝ` is Mathlib's
`TensorProduct.prodRight`, and the product cone is the preimage under it of the product
`σ₁ × σ₂ ⊆ (N₁)_ℝ × (N₂)_ℝ`, which is Mathlib's `Submodule.prod`. Hence `a ⊗ₜ (l₁, l₂)` lies in the
product cone if and only if `a ⊗ₜ l₁ ∈ σ₁` and `a ⊗ₜ l₂ ∈ σ₂`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2, §3.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- The *product cone* of pointed cones `σ₁ ⊆ 𝕜 ⊗[R] L₁` and `σ₂ ⊆ 𝕜 ⊗[R] L₂`: the pointed cone
in `𝕜 ⊗[R] (L₁ × L₂)` of the elements whose image `(u₁, u₂)` under the identification
`TensorProduct.prodRight` with `(𝕜 ⊗[R] L₁) × (𝕜 ⊗[R] L₂)` has `u₁ ∈ σ₁` and `u₂ ∈ σ₂`. For
lattices `N₁, N₂` and `𝕜 = ℝ`, `R = ℤ`, this is `σ₁ × σ₂ ⊆ (N₁ ⊕ N₂)_ℝ`. -/
@[mmp "def_tsr_product_cone"]
public noncomputable abbrev PointedCone.prodBaseChange {R 𝕜 L₁ L₂ : Type*} [CommSemiring R]
    [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommMonoid L₁]
    [Module R L₁] [AddCommMonoid L₂] [Module R L₂]
    (σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] L₁)) (σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] L₂)) :
    _root_.PointedCone 𝕜 (𝕜 ⊗[R] (L₁ × L₂)) :=
  _root_.PointedCone.comap (TensorProduct.prodRight R 𝕜 𝕜 L₁ L₂).toLinearMap (σ₁.prod σ₂)

/-- Membership in the product cone: the image under `TensorProduct.prodRight` lies in both
factors. -/
theorem PointedCone.mem_prodBaseChange_iff {R 𝕜 L₁ L₂ : Type*} [CommSemiring R]
    [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommMonoid L₁]
    [Module R L₁] [AddCommMonoid L₂] [Module R L₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] L₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] L₂)}
    {x : 𝕜 ⊗[R] (L₁ × L₂)} :
    x ∈ PointedCone.prodBaseChange σ₁ σ₂ ↔
      (TensorProduct.prodRight R 𝕜 𝕜 L₁ L₂ x).1 ∈ σ₁ ∧
        (TensorProduct.prodRight R 𝕜 𝕜 L₁ L₂ x).2 ∈ σ₂ :=
  Iff.rfl

end MMP

end
