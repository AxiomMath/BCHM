module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponent
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# Values of `boundaryMonomialExponent` on primitive ray generators

Let `𝕜` be an ordered commutative ring, `M` and `N` abelian groups with a pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `ι` a finite type. Let `σ` be a pointed cone in `𝕜 ⊗[ℤ] N` and
`φ : N →ₗ[ℤ] (ι → ℤ)` a linear map such that `PointedCone.IsWeaklySemistable p σ φ` holds. The
functional `boundaryMonomialExponent φ : Module.Dual ℤ N` sends `v : N` to `∑ i, φ v i`. It takes
the value `1` on the primitive generator of every ray of `σ`.

## Main results

* `PointedCone.IsWeaklySemistable.boundaryMonomialExponent_apply_eq_one`: if
  `PointedCone.IsWeaklySemistable p σ φ` holds and `v` is the primitive generator of a ray of `σ`,
  then `boundaryMonomialExponent φ v = 1`.

## Implementation notes

A free abelian group of finite rank is modelled as `ι → ℤ` for a finite type `ι`, and the pairing
of a functional `ψ : Module.Dual ℤ N` with `v : N` is the evaluation `ψ v`. A pointed cone `ρ` is a
ray of `σ` when `PointedCone.IsRayOf p ρ σ`, and `v : N` is its primitive generator when the
lattice points of `ρ` are the `n • v` with `n : ℕ` and `ρ` is the conic hull of `1 ⊗ₜ v`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

/-- If `IsWeaklySemistable p σ φ` holds, then `boundaryMonomialExponent φ` takes the value `1` on
the primitive generator `v` of every ray `ρ` of `σ`. -/
@[mmp "lem_tsr_ws_psi_pairing"]
public theorem PointedCone.IsWeaklySemistable.boundaryMonomialExponent_apply_eq_one
    {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (h : PointedCone.IsWeaklySemistable p σ φ) {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    boundaryMonomialExponent φ v = 1 := by
  obtain ⟨j, hj⟩ := h.2 ρ hρ v hv hρv
  simp [hj, Pi.single_apply]

end MMP

end
