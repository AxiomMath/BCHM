module
public import MMP.Attr
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Primitive generators of rays spanned by basis vectors

Let `b` be a `ℤ`-basis of an abelian group `N`. For each index `i`, the ray
`ρᵢ = PointedCone.hull 𝕜 {1 ⊗ₜ b i}` in `𝕜 ⊗[ℤ] N` has primitive generator `b i`: a lattice
point `v ∈ N` satisfies both `ρᵢ ∩ N = ℕ v` and `ρᵢ = PointedCone.hull 𝕜 {1 ⊗ₜ v}` if and only
if `v = b i`.

## Main results

* `PointedCone.primitive_generator_hull_tmul_basis_iff`: a lattice point `v` is the primitive
  generator of `PointedCone.hull 𝕜 {1 ⊗ₜ b i}` if and only if `v = b i`.

## Implementation notes

The result is stated over any linearly ordered field `𝕜` in place of `ℝ`, for a `ℤ`-basis `b`
indexed by an arbitrary type. A lattice point `v ∈ N` is the primitive generator of a ray `ρ`
when `TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' ρ = Set.range (fun k : ℕ => k • v)` and
`ρ = PointedCone.hull 𝕜 {1 ⊗ₜ v}`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct

public section

namespace MMP

private lemma tmul_mem_hull_basis_iff {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] (b : Module.Basis ι ℤ N) (i : ι) (n : N) :
    (1 : 𝕜) ⊗ₜ[ℤ] n ∈ (_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) ↔ ∃ k : ℕ, k • b i = n := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, h⟩ := PointedCone.mem_hull_singleton.1 hm
    have hc : ∀ j, r • (b.repr (b i) j : 𝕜) = (b.repr n j : 𝕜) := by
      intro j
      have := congrArg (fun x => (b.baseChange 𝕜).repr x j) h
      simpa [Module.Basis.baseChange_repr_tmul] using this
    have hj : ∀ j, j ≠ i → b.repr n j = 0 := by
      intro j hji
      have := hc j
      simp [Finsupp.single_apply, hji] at this
      exact_mod_cast this.symm
    have hi : (b.repr n i : 𝕜) = r := by
      have := hc i
      simpa using this.symm
    have hpos : 0 ≤ b.repr n i := by
      have : (0:𝕜) ≤ (b.repr n i : 𝕜) := hi ▸ hr
      exact_mod_cast this
    refine ⟨(b.repr n i).toNat, b.repr.injective ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [Int.toNat_of_nonneg hpos]
    · simp [Finsupp.single_apply, hji, hj j hji]
  · rintro ⟨k, rfl⟩
    refine PointedCone.mem_hull_singleton.2 ⟨k, by positivity, ?_⟩
    simp [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul 𝕜]

/-- Let `b` be a `ℤ`-basis of `N` and `ρᵢ = PointedCone.hull 𝕜 {1 ⊗ₜ b i}` in `𝕜 ⊗[ℤ] N`. A
lattice point `v ∈ N` is the primitive generator of `ρᵢ`, that is, the lattice points of `ρᵢ`
are the natural multiples of `v` and `ρᵢ = PointedCone.hull 𝕜 {1 ⊗ₜ v}`, if and only if
`v = b i`. -/
@[mmp "lem_tsr_smooth_cone_rays"]
public theorem PointedCone.primitive_generator_hull_tmul_basis_iff
    {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    (b : Module.Basis ι ℤ N) (i : ι) (v : N) :
    (TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
        ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
          Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} =
        _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) ↔ v = b i := by
  have hS : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
        ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
          Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • b i) := by
    ext n
    simp [tmul_mem_hull_basis_iff b i n]
  constructor
  · rintro ⟨h1, -⟩
    rw [hS] at h1
    have hv : v ∈ Set.range (fun k : ℕ => k • b i) := by
      rw [h1]; exact ⟨1, by simp⟩
    have hb : b i ∈ Set.range (fun k : ℕ => k • v) := by
      rw [← h1]; exact ⟨1, by simp⟩
    obtain ⟨k', rfl⟩ := hv
    obtain ⟨k, hk⟩ := hb
    simp only [smul_smul] at hk
    have := congrArg (fun x => b.repr x i) hk
    simp at this
    have h2 : k' = 1 := by
      have h : k * k' = 1 := by exact_mod_cast this
      exact (mul_eq_one.1 h).2
    simp [h2]
  · rintro rfl
    exact ⟨hS, rfl⟩

end MMP

end
