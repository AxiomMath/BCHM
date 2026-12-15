module
public import MMP.Analysis.Convex.RationalCone.Ray
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The height of a weakly semistable cone

Let `M` and `N` be abelian groups, `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a bilinear pairing, written
`⟨m, v⟩ = p m v`, `𝕜` an ordered commutative ring and `ι` an index type. Let `σ` be a pointed cone
in `𝕜 ⊗[ℤ] N` and `φ : N →ₗ[ℤ] (ι → ℤ)` a homomorphism such that `(σ, φ)` is a weakly semistable
cone (`PointedCone.IsWeaklySemistable p σ φ`). Then the primitive generator `v_ρ` of every ray `ρ`
of `σ` satisfies `φ v_ρ = e_j` for some `j : ι`, where `e_j = Pi.single j 1`, and every index
arises this way. For `m : M` the *height* `μ(m) : ι → ℤ` has the components
`μ_j(m) = min {⟨m, v_ρ⟩ : ρ a ray of σ, φ v_ρ = e_j}`.

## Main definitions

* `PointedCone.height`: the height `μ(m) : ι → ℤ` of `m : M` with respect to `(σ, φ)`.

## Implementation notes

The conventions are those of `PointedCone.IsWeaklySemistable`: rays are the cones `ρ` with
`PointedCone.IsRayOf p ρ σ`, and `v` is the primitive generator of `ρ` when the lattice points of
`ρ` are the `k • v` with `k : ℕ` and `ρ` is the conic hull of `1 ⊗ₜ v`.

The minimum is the infimum `sInf` of the set of values in `ℤ`. For a weakly semistable cone with
finitely many rays this set is finite and nonempty for every `j`, so the infimum is attained and is
the minimum. The definition is made for every pair `(σ, φ)`; when the set is empty or unbounded
below, `sInf` takes the value `0`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- For abelian groups `M` and `N`, a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, an ordered commutative ring
`𝕜`, a pointed cone `σ` in `𝕜 ⊗[ℤ] N`, a type `ι` and a homomorphism `φ : N →ₗ[ℤ] (ι → ℤ)`, the
*height* of `m : M` is the function `ι → ℤ` whose `j`-th component is the infimum of `p m v` over
the rays `ρ` of `σ` (`PointedCone.IsRayOf p ρ σ`) whose primitive generator `v` satisfies
`φ v = Pi.single j 1`. -/
@[mmp "def_tsr_ws_height"]
public noncomputable def PointedCone.height {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ))
    (m : M) : ι → ℤ :=
  fun j => sInf {a : ℤ | ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
    PointedCone.IsRayOf p ρ σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      φ v = Pi.single j 1 ∧ p m v = a}

end MMP

end
