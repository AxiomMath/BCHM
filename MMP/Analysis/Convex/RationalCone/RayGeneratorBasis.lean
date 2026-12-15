module
public import MMP.Analysis.Convex.RationalCone.Ray
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Primitive ray generators extend to lattice bases

Let `N` be a lattice of rank `n + 1`, let `N_ℝ = ℝ ⊗[ℤ] N`, let `σ ⊆ N_ℝ` be a cone and let `ρ`
be a ray of `σ` with primitive generator `v_ρ ∈ N`, so that `ρ ∩ N = {k v_ρ : k ∈ ℕ}` and
`ρ = ℝ_{≥0} v_ρ`. Then `v_ρ` is the first vector of a basis `e_0 = v_ρ, e_1, …, e_n` of `N`.
Indeed the line `ℝ v_ρ` meets `N` in `ℤ v_ρ`, so `N / ℤ v_ρ` is torsion-free and finitely
generated, hence free, and a lift of a basis of the quotient together with `v_ρ` is a basis of `N`.
The same holds with `ℝ` replaced by any linearly ordered field `𝕜`.

## Main results

* `PointedCone.IsRayOf.exists_basis_apply_zero_eq`: if `ρ` is a ray of a pointed cone
  `σ ⊆ 𝕜 ⊗[ℤ] N` and `v ∈ N` is its primitive generator, there are `n : ℕ` and a basis `b` of `N`
  indexed by `Fin (n + 1)` with `b 0 = v`.

## Implementation notes

The primitive generator is recorded as a hypothesis on `v`: the preimage of `ρ` under `x ↦ 1 ⊗ₜ x`
is `{k • v : k ∈ ℕ}`, and `ρ = PointedCone.hull 𝕜 {1 ⊗ₜ v}`. The ray `ρ` is given by
`PointedCone.IsRayOf p ρ σ`, which makes `ρ` a one-dimensional face of `σ` with respect to a
pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with an arbitrary lattice `M`. With `v` given, the cone `σ` need
not be rational polyhedral or strictly convex: the one-dimensionality of `ρ` shows `v ≠ 0`, and the
two hypotheses on `v` show that `v` is not a proper multiple in `N`. The basis is indexed by
`Fin (n + 1)`, with `v` the vector of index `0`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §1.2
* W. Fulton, *Introduction to Toric Varieties*, §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

private theorem exists_nat_smul_eq_of_zsmul_eq_zsmul {𝕜 N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) (x : N) (m j : ℤ) (hm : 0 < m) (hj : 0 ≤ j)
    (h : m • x = j • v) : ∃ k : ℕ, k • v = x := by
  have hx : x ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    simp only [Set.mem_preimage, SetLike.mem_coe, TensorProduct.mk_apply]
    rw [hv.2, PointedCone.mem_hull_singleton]
    have hm' : (m : 𝕜) ≠ 0 := by exact_mod_cast hm.ne'
    refine ⟨(j : 𝕜) / m, div_nonneg (by exact_mod_cast hj) (by exact_mod_cast hm.le), ?_⟩
    have h1 : (m : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] x) = (j : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_smul, h]
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hm', one_smul]
  rwa [hv.1] at hx

private theorem mem_span_singleton_of_zsmul_eq_zsmul {𝕜 N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) (x : N) (m j : ℤ) (hm : 0 < m)
    (h : m • x = j • v) : x ∈ Submodule.span ℤ {v} := by
  rcases le_total 0 j with hj | hj
  · obtain ⟨k, hk⟩ := exists_nat_smul_eq_of_zsmul_eq_zsmul hv x m j hm hj h
    exact Submodule.mem_span_singleton.2 ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ :=
      exists_nat_smul_eq_of_zsmul_eq_zsmul hv (-x) m (-j) hm (by omega) (by simp [h])
    refine Submodule.mem_span_singleton.2 ⟨-k, ?_⟩
    have : (k : ℤ) • v = -x := by simpa using hk
    simp only [neg_smul, this, neg_neg]

private theorem mem_span_singleton_of_zsmul_mem_span_singleton {𝕜 N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) (x : N) (m : ℤ) (hm : m ≠ 0)
    (h : m • x ∈ Submodule.span ℤ {v}) : x ∈ Submodule.span ℤ {v} := by
  obtain ⟨j, hj⟩ := Submodule.mem_span_singleton.1 h
  rcases lt_or_gt_of_ne hm with hm | hm
  · exact mem_span_singleton_of_zsmul_eq_zsmul hv x (-m) (-j) (by omega) (by simp [← hj])
  · exact mem_span_singleton_of_zsmul_eq_zsmul hv x m j hm hj.symm

private theorem ne_zero_of_finrank_span_eq_one {𝕜 N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}
    (hρ : Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1)
    (hv : ρ = PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) : v ≠ 0 := by
  rintro rfl
  have : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro y hy
    rw [hv, SetLike.mem_coe, PointedCone.mem_hull_singleton] at hy
    obtain ⟨r, -, rfl⟩ := hy
    simp
  rw [this] at hρ
  simp at hρ

private theorem exists_basis_apply_zero_eq_of_saturated {N : Type*}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (v : N) (hv0 : v ≠ 0)
    (hsat : ∀ (x : N) (m : ℤ), m ≠ 0 → m • x ∈ Submodule.span ℤ {v} → x ∈ Submodule.span ℤ {v}) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℤ N), b 0 = v := by
  set S : Submodule ℤ N := Submodule.span ℤ {v} with hS
  haveI : NoZeroSMulDivisors ℤ (N ⧸ S) := by
    refine ⟨fun {m q} hmq => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    by_cases hm : m = 0
    · exact Or.inl hm
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmq
      exact (Submodule.Quotient.mk_eq_zero S).2 (hsat x m hm hmq)
  haveI : Module.IsTorsionFree ℤ (N ⧸ S) := inferInstance
  haveI : Module.Free ℤ (N ⧸ S) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property S.mkQ (LinearMap.id) (Submodule.mkQ_surjective S)
  have hs' : ∀ q, S.mkQ (s q) = q := fun q => by simpa using congrArg (fun f => f q) hs
  have hinj : Function.Injective s := fun a b h => by
    rw [← hs' a, ← hs' b, h]
  let b0 := (Module.finBasis ℤ (N ⧸ S)).map (LinearEquiv.ofInjective s hinj)
  refine ⟨_, Module.Basis.mkFinCons v b0 ?_ ?_, ?_⟩
  · intro c x hx hcx
    obtain ⟨q, rfl⟩ := hx
    have h1 := congrArg S.mkQ hcx
    have hvS : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span rfl)
    simp only [map_add, map_smul, hvS, smul_zero, zero_add, hs', map_zero] at h1
    subst h1
    simp only [map_zero, add_zero] at hcx
    exact (smul_eq_zero.1 hcx).resolve_right hv0
  · intro z
    have : z - s (S.mkQ z) ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      have := hs' (S.mkQ z)
      simp only [Submodule.mkQ_apply] at this ⊢
      rw [this]
      simp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    refine ⟨-a, ⟨S.mkQ z, ?_⟩⟩
    rw [neg_smul, ha]
    abel
  · simp [Module.Basis.mkFinCons]

/-- **Primitive ray generators extend to bases.** Let `ρ` be a ray of a pointed cone
`σ ⊆ 𝕜 ⊗[ℤ] N` and let `v ∈ N` be its primitive generator, i.e. the lattice points of `ρ` are the
natural multiples of `v` and `ρ = 𝕜_{≥0} (1 ⊗ v)`. Then there are `n : ℕ` and a basis `b` of `N`
indexed by `Fin (n + 1)` with `b 0 = v`. -/
@[mmp "lem_tsr_cone_ray_basis"]
public theorem PointedCone.IsRayOf.exists_basis_apply_zero_eq {𝕜 M N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {ρ σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℤ N), b 0 = v :=
  exists_basis_apply_zero_eq_of_saturated v (ne_zero_of_finrank_span_eq_one hρ.2 hv.2)
    (mem_span_singleton_of_zsmul_mem_span_singleton hv)

end MMP

end
