module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionPullback
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionIsFan

/-!
# Images of cones of a pulled-back linearity subdivision

Let `φ : N → N'` be a homomorphism of lattices with dual map `φ^* : M' → M`, let `σ ⊆ N_ℝ` be a
rational polyhedral cone and `σ' ⊆ N'_ℝ` a strictly convex rational polyhedral cone with
`φ_ℝ(σ) ⊆ σ'`, and let `A' ⊆ M'` be finite and nonempty. Suppose that for every face `F` of `σ`
and every cone `τ` of the linearity subdivision `Σ_{A'}` of `σ'`, the intersection
`τ ∩ φ_ℝ(F)` is a face of `τ`. Then the image `φ_ℝ(G)` of every cone `G` of the linearity
subdivision `Σ_{φ^*A'}` of `σ` is a cone of `Σ_{A'}`.

Indeed `G = F ∩ φ_ℝ⁻¹(τ)` for a face `F` of `σ` and a `τ ∈ Σ_{A'}`, so `φ_ℝ(G) = τ ∩ φ_ℝ(F)`,
a face of `τ`, and `Σ_{A'}` is a fan.

## Main results

* `PointedCone.IsRationalPolyhedral.map_mem_linearitySubdivision_of_mem_linearitySubdivision_image`
  asserts that if `τ ⊓ F.map φ_𝕜` is a face of `τ` for all faces `F` of `σ` and all
  `τ ∈ Σ_{A'}`, then `G.map φ_𝕜 ∈ Σ_{A'}` for every `G ∈ Σ_{φ^* A'}`.

## Implementation notes

Abramovich and Karu [AK00] state this result for `N' = ℤ^k`, `σ' = ℝ^k_{≥0}` and `A' ⊆ ℕ^k`;
here `σ'` is any strictly convex rational polyhedral cone containing `φ_ℝ(σ)`, and the condition
`A' ⊆ P_{σ'}` is not imposed. As in
`PointedCone.IsRationalPolyhedral.exists_eq_inter_preimage_of_mem_linearitySubdivision_image`,
the lattices and their duals are encoded by perfect pairings `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`,
`p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ`, the dual map `φ^*` is a map `ψ : M' →ₗ[ℤ] M` with
`p (ψ m') u = p' m' (φ u)`, the real extension `φ_ℝ` is `φ.baseChange 𝕜` for a linearly ordered
field `𝕜`, and `φ^* A'` is `A'.image ψ`. The image `φ_ℝ(F)` of a cone is `PointedCone.map`, and
the set `τ ∩ φ_ℝ(F)` is the pointed cone `τ ⊓ F.map (φ.baseChange 𝕜)`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open TensorProduct

public section

namespace MMP

/-- Let `φ : N →ₗ[ℤ] N'` be a map of lattices with dual map `ψ : M' →ₗ[ℤ] M`, `σ ⊆ 𝕜 ⊗[ℤ] N`
a rational polyhedral cone and `σ' ⊆ 𝕜 ⊗[ℤ] N'` a strictly convex rational polyhedral cone with
`φ_𝕜(σ) ⊆ σ'`, and `A' ⊆ M'` finite and nonempty. If `τ ∩ φ_𝕜(F)` is a face of `τ` for every face
`F` of `σ` and every cone `τ` of the linearity subdivision `Σ_{A'}` of `σ'`, then `φ_𝕜(G)` is a
cone of `Σ_{A'}` for every cone `G` of the linearity subdivision `Σ_{ψ A'}` of `σ`. -/
@[mmp "lem_tsr_ak_image_cone"]
public theorem PointedCone.IsRationalPolyhedral.map_mem_linearitySubdivision_of_mem_linearitySubdivision_image
    {𝕜 M N M' N' : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [DecidableEq M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [AddCommGroup M'] [AddCommGroup N'] [Module.Free ℤ N'] [Module.Finite ℤ N']
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ} [p'.IsPerfPair]
    {φ : N →ₗ[ℤ] N'} {ψ : M' →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u))
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {σ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N')}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσ' : PointedCone.IsRationalPolyhedral σ')
    (hσ's : (σ' : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N')).Salient)
    (hσσ' : Set.MapsTo (φ.baseChange 𝕜) (σ : Set (𝕜 ⊗[ℤ] N)) (σ' : Set (𝕜 ⊗[ℤ] N')))
    {A' : Finset M'} (hA' : A'.Nonempty)
    (hface : ∀ F : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsExposedFaceOf p F σ →
      ∀ τ ∈ linearitySubdivision 𝕜 p' σ' A' hA',
        PointedCone.IsExposedFaceOf p' (τ ⊓ F.map (φ.baseChange 𝕜)) τ)
    {G : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hG : G ∈ linearitySubdivision 𝕜 p σ (A'.image ψ) (hA'.image ψ)) :
    G.map (φ.baseChange 𝕜) ∈ linearitySubdivision 𝕜 p' σ' A' hA' := by
  obtain ⟨F, hF, τ, hτ, hGeq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_eq_inter_preimage_of_mem_linearitySubdivision_image
      hφψ hσ hσ' hσ's hσσ' hA' hG
  have hmap : G.map (φ.baseChange 𝕜) = τ ⊓ F.map (φ.baseChange 𝕜) := by
    apply SetLike.coe_injective
    rw [PointedCone.coe_map, hGeq]
    ext v
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
      Submodule.coe_inf, PointedCone.coe_map]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨hu2, u, hu1, rfl⟩
    · rintro ⟨hv, u, hu, rfl⟩
      exact ⟨u, ⟨hu, hv⟩, rfl⟩
  rw [hmap]
  exact (PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq p' hσ' hσ's
    A' hA').1.mem_of_isExposedFaceOf τ hτ _ (hface F hF τ hτ)

end MMP

end
