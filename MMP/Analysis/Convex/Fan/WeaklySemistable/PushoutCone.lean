module
public import Mathlib
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutDual

/-!
# The pushout cone of a weakly semistable cone

Let `𝕜` be an ordered commutative ring, `N` an abelian group, `σ` a pointed cone in `𝕜 ⊗[ℤ] N`,
`φ : N →ₗ[ℤ] (ι → ℤ)` a linear map and `h : Matrix ι κ ℤ` with `κ` finite. Let `N_h` be the
submodule `pushoutDual φ h` of the pairs `(n, c) ∈ N × (κ → ℤ)` with `φ n = h *ᵥ c`, and let
`π_{N,𝕜} : 𝕜 ⊗[ℤ] N_h → 𝕜 ⊗[ℤ] N` and `φ_{h,𝕜} : 𝕜 ⊗[ℤ] N_h → 𝕜 ⊗[ℤ] (κ → ℤ)` be the base changes
to `𝕜` of the two projections. Write `𝕜^κ_{≥0}` for the nonnegative orthant of `𝕜 ⊗[ℤ] (κ → ℤ)`,
the vectors all of whose coordinates are nonnegative. The *pushout cone* is
`σ_h = {u ∈ 𝕜 ⊗[ℤ] N_h : π_{N,𝕜}(u) ∈ σ, φ_{h,𝕜}(u) ∈ 𝕜^κ_{≥0}}`.

## Main definitions

* `pushoutCone σ φ h`: the pointed cone of `u ∈ 𝕜 ⊗[ℤ] N_h` with `π_{N,𝕜}(u) ∈ σ` and `φ_{h,𝕜}(u)`
  in the orthant `𝕜^κ_{≥0}`.

## Implementation notes

The cone is defined over an arbitrary ordered commutative ring `𝕜` in place of `ℝ`, and `N_h` is
the subtype of the submodule `pushoutDual φ h` of `N × (κ → ℤ)`. The maps `π_{N,𝕜}` and `φ_{h,𝕜}`
are the base changes `LinearMap.baseChange 𝕜` of
`LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype` and
`LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype`.

The orthant `𝕜^κ_{≥0}` is the set of `u` with `0 ≤ ⟨u, 1 ⊗ₜ LinearMap.proj l⟩` for every `l : κ`,
where `⟨·, ·⟩` is `pairingBaseChange 𝕜` of the evaluation pairing of `κ → ℤ` with
`Module.Dual ℤ (κ → ℤ)`; it is the dual cone `PointedCone.dual` of the vectors
`1 ⊗ₜ LinearMap.proj l`. The cone `σ_h` is the intersection of the preimages `PointedCone.comap`
of `σ` and of the orthant.

Neither the weak semistability of `(σ, φ)` (`PointedCone.IsWeaklySemistable`) nor the nonnegativity
of `h` is needed to define `σ_h`, and neither is assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- The *pushout cone* of a pointed cone `σ` in `𝕜 ⊗[ℤ] N` along `φ : N →ₗ[ℤ] (ι → ℤ)` and
`h : Matrix ι κ ℤ`: the pointed cone of the `u ∈ 𝕜 ⊗[ℤ] pushoutDual φ h` such that the base change
to `𝕜` of the projection `pushoutDual φ h → N` maps `u` into `σ`, and the base change to `𝕜` of the
projection `pushoutDual φ h → (κ → ℤ)` maps `u` to a vector `v` with
`0 ≤ pairingBaseChange 𝕜 LinearMap.id.flip v (1 ⊗ₜ LinearMap.proj l)` for every `l : κ`. -/
@[mmp "def_tsr_ws_pushout_cone"]
public noncomputable abbrev pushoutCone {𝕜 N ι κ : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup N] [Fintype κ] (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] pushoutDual φ h) :=
  _root_.PointedCone.comap
      ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜) σ ⊓
    _root_.PointedCone.comap
      ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜)
      (_root_.PointedCone.dual
        (pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip).flip
        (Set.range fun l : κ => (1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)))

end MMP

end
