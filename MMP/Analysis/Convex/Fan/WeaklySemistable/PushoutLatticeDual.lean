module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutCone
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutDual
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLattice
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutDualBaseChange
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLatticeFree

/-!
# Duality between the pushout lattice and the pushout dual

Let `M` and `N` be lattices and `p : M → N → ℤ` a perfect pairing, written `⟨m, n⟩ = p m n`. Fix
natural numbers `k` and `k'`, a surjective homomorphism `φ : N → ℤ^k` with dual `φ^* : ℤ^k → M`,
and a `k × k'` integer matrix `h`, acting by `h(a)_l = ∑_j a_j h_{jl}` on `a ∈ ℤ^k` and by its
transpose `h^T(c) = h c` on `c ∈ ℤ^{k'}`. The pushout lattice
`M_h = (M ⊕ ℤ^{k'}) / {(φ^* a, -h(a)) : a ∈ ℤ^k}` (`pushoutLattice`) and the pushout dual
`N_h = {(n, c) ∈ N ⊕ ℤ^{k'} : φ(n) = h^T(c)}` (`pushoutDual`) are dual: writing `[m, c']` for the
class of `(m, c')` in `M_h`, there is an isomorphism `M_h ≅ Hom(N_h, ℤ)` sending `[m, c']` to
`(n, c) ↦ ⟨m, n⟩ + ∑_l c'_l c_l`.

## Main results

* `exists_linearEquiv_pushoutLattice_dual_pushoutDual`: for surjective `φ`, there is a linear
  equivalence `M_h ≃ₗ[ℤ] Module.Dual ℤ N_h` sending `[m, c']` to `(n, c) ↦ ⟨m, n⟩ + ∑_l c'_l c_l`.

## Implementation notes

`exists_linearEquiv_pushoutLattice_dual_pushoutDual` assumes only that `φ` is surjective, and
allows an arbitrary integer matrix `h`. Weak semistable reduction uses the case where `φ` satisfies
`PointedCone.IsWeaklySemistable p σ φ` for a pointed cone `σ` in `ℝ ⊗[ℤ] N` and `h` has nonnegative
entries; every weakly semistable `φ` is surjective. A surjective `φ` makes `M_h` free of finite
rank (`pushoutLattice_free_finite_finrank`). Surjectivity of `φ` cannot be dropped: for `N = ℤ`,
`k = 1`, `φ = 2 · id` and `k' = 0`, the pushout dual `N_h` is `0` while the pushout lattice `M_h`
is `ℤ / 2ℤ`.

Duality `M_h ≅ Hom(N_h, ℤ)` is expressed as an existential: a linear equivalence
`M_h ≃ₗ[ℤ] Module.Dual ℤ N_h` with value `(n, c) ↦ ⟨m, n⟩ + ∑_l c'_l c_l` at each class `[m, c']`.
Classes `[m, c']` generate `M_h`, so a linear map out of `M_h` is determined by its values on
classes `[m, c']`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open Matrix TensorProduct

public section

namespace MMP

/-- If `N` is free of finite rank, `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` is a perfect pairing and
`φ : N →ₗ[ℤ] (ι → ℤ)` is surjective, then for every `h : Matrix ι κ ℤ` there is a linear
equivalence `e : pushoutLattice p φ h ≃ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h)` sending the class of
`(m, c')` to the functional `(n, c) ↦ p m n + ∑ l, c' l * c l`. -/
@[mmp "lem_tsr_ws_pushout_lattice_dual"]
public theorem exists_linearEquiv_pushoutLattice_dual_pushoutDual {M N ι κ : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι]
    [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective φ) (h : Matrix ι κ ℤ) :
    ∃ e : pushoutLattice p φ h ≃ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h),
      ∀ m c' x, e (Submodule.Quotient.mk (m, c')) x =
        p m x.1.1 + ∑ l, c' l * x.1.2 l := by
  classical
  obtain ⟨hfree, hfin, -⟩ := pushoutLattice_free_finite_finrank (p := p) hφ h
  obtain ⟨β, hβ⟩ := exists_linearEquiv_pushoutDual_baseChange p φ h ℤ
  let T : (N × (κ → ℤ)) ≃ₗ[ℤ] ((ℤ ⊗[ℤ] N) × (κ → ℤ)) :=
    LinearEquiv.prodCongr (TensorProduct.lid ℤ N).symm (LinearEquiv.refl ℤ (κ → ℤ))
  have hh : h.map (Int.cast : ℤ → ℤ) = h := by ext; simp
  have hT : ∀ x, T x = (1 ⊗ₜ x.1, x.2) := fun x => rfl
  have hmap : (pushoutDual φ h).map T.toLinearMap =
      pushoutDual ((piScalarRight ℤ ℤ ℤ ι).toLinearMap ∘ₗ φ.baseChange ℤ)
        (h.map (Int.cast : ℤ → ℤ)) := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : φ x.1 = h *ᵥ x.2 := by simpa [LinearMap.mem_eqLocus] using hx
      simp [LinearMap.mem_eqLocus, hT, hx', hh]
    · intro hy
      obtain ⟨⟨a, c⟩, rfl⟩ : ∃ x, T x = y := T.surjective y
      refine ⟨(a, c), ?_, rfl⟩
      have hy' : (piScalarRight ℤ ℤ ℤ ι).toLinearMap (φ.baseChange ℤ (1 ⊗ₜ a)) = h *ᵥ c := by
        simpa [LinearMap.mem_eqLocus, hT, hh] using hy
      simpa [LinearMap.mem_eqLocus] using hy'
  let γ : pushoutDual φ h ≃ₗ[ℤ] pushoutDual
      ((piScalarRight ℤ ℤ ℤ ι).toLinearMap ∘ₗ φ.baseChange ℤ) (h.map (Int.cast : ℤ → ℤ)) :=
    LinearEquiv.ofSubmodules T _ _ hmap
  have hγ : ∀ x, ((γ x : _) : (ℤ ⊗[ℤ] N) × (κ → ℤ)) = (1 ⊗ₜ x.1.1, x.1.2) := fun x => rfl
  haveI := hfree
  haveI := hfin
  refine ⟨(Module.evalEquiv ℤ (pushoutLattice p φ h)).trans (γ.trans β).dualMap, fun m c' x => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
  have := hβ (γ x) m c'
  rw [hγ] at this
  simpa using this

end MMP

end
