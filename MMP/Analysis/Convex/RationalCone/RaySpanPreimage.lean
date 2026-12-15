module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray

/-!
# The preimage of a span of `1 ⊗ₜ v` in `𝕜 ⊗[ℤ] N`

For an abelian group `N` and a linearly ordered ring `𝕜`, the preimage of a subset of `𝕜 ⊗[ℤ] N`
under `x ↦ 1 ⊗ₜ x` consists of the elements of `N` whose image lies in the subset. For `v : N`,
suppose this preimage of the pointed cone spanned by `1 ⊗ₜ v` is `{k • v | k ∈ ℕ}`. Then the
preimage of the `𝕜`-linear span of `1 ⊗ₜ v` is the `ℤ`-span of `v`.

## Main results

* `PointedCone.preimage_span_singleton_tmul_eq_span_singleton`: the preimage of the `𝕜`-linear
  span of `1 ⊗ₜ v` under `x ↦ 1 ⊗ₜ x` is the `ℤ`-span of `v`, provided the preimage of the pointed
  cone spanned by `1 ⊗ₜ v` is `{k • v | k ∈ ℕ}`.
-/

open TensorProduct

public section

namespace MMP

/-- If `ρ` is the pointed cone spanned by `1 ⊗ₜ v` and its preimage under `x ↦ 1 ⊗ₜ x` is
`{k • v | k ∈ ℕ}`, then the preimage under `x ↦ 1 ⊗ₜ x` of the `𝕜`-linear span of `1 ⊗ₜ v` is the
`ℤ`-span of `v`. -/
@[mmp "lem_tsr_ray_generator_saturated"]
public theorem PointedCone.preimage_span_singleton_tmul_eq_span_singleton {𝕜 N : Type*} [Ring 𝕜]
    [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup N] {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {v : N} (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) =
      Set.range (fun k : ℕ => k • v))
    (hρ : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (Submodule.span 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} : Set (𝕜 ⊗[ℤ] N)) =
      (Submodule.span ℤ {v} : Set N) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton, mk_apply]
  constructor
  · rintro ⟨t, ht⟩
    rcases le_total 0 t with h | h
    · have hx : (1 : 𝕜) ⊗ₜ[ℤ] x ∈ ρ := by
        rw [hρ, PointedCone.mem_hull_singleton]
        exact ⟨t, h, ht⟩
      have hx' : x ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hx
      rw [hv] at hx'
      obtain ⟨k, hk⟩ := hx'
      exact ⟨k, by simpa using hk⟩
    · have hx : (1 : 𝕜) ⊗ₜ[ℤ] (-x) ∈ ρ := by
        rw [hρ, PointedCone.mem_hull_singleton]
        refine ⟨-t, by simpa using h, ?_⟩
        rw [TensorProduct.tmul_neg, ← ht, neg_smul]
      have hx' : -x ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hx
      rw [hv] at hx'
      obtain ⟨k, hk⟩ := hx'
      refine ⟨-(k : ℤ), ?_⟩
      have : x = -(k • v) := by simp only at hk; rw [hk]; simp
      rw [this]
      simp
  · rintro ⟨n, rfl⟩
    refine ⟨(n : 𝕜), ?_⟩
    rw [Int.cast_smul_eq_zsmul, TensorProduct.tmul_smul]

end MMP

end
