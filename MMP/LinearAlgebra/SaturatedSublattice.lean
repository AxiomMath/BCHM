module
public import Mathlib
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing

/-!
# Saturated sublattices

A subgroup `N₁` of an abelian group `N` is *saturated* if the quotient `N ⧸ N₁` is torsion free.
Write `(N₁)_ℝ ⊆ ℝ ⊗[ℤ] N` for the real span of `N₁`, the `ℝ`-span of the elements `1 ⊗ₜ n` with
`n ∈ N₁`. A saturated subgroup is cut out by its real span: an element `n : N` such that `1 ⊗ₜ n`
lies in `(N₁)_ℝ` already lies in `N₁`, that is `N ∩ (N₁)_ℝ = N₁`. In particular, when `N` is a
lattice, that is a finitely generated free abelian group, a saturated subgroup of `N`, called a
*saturated sublattice*, is determined by its real span.

## Main results

* `MMP.comap_baseChange_real_eq_of_isTorsionFree_quotient`: for a subgroup `N₁` of an abelian
  group `N` with `N ⧸ N₁` torsion free, the preimage of `N₁.baseChange ℝ ⊆ ℝ ⊗[ℤ] N` under
  `n ↦ 1 ⊗ₜ n` is `N₁`.

## Implementation notes

The real span `(N₁)_ℝ` is `Submodule.baseChange ℝ N₁`, which equals
`Submodule.span ℝ (TensorProduct.mk ℤ ℝ N 1 '' N₁)` by `Submodule.baseChange_eq_span`. The
intersection `N ∩ (N₁)_ℝ` is the preimage of `(N₁)_ℝ` under the canonical map
`TensorProduct.mk ℤ ℝ N 1 : N → ℝ ⊗[ℤ] N`, which is injective when `N` is a lattice.
`MMP.comap_baseChange_real_eq_of_isTorsionFree_quotient` is stated for an arbitrary abelian group
`N`, without assuming that `N` is a lattice.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
-/

open TensorProduct

public section

namespace MMP

/-- If `N₁` is a subgroup of an abelian group `N` such that `N ⧸ N₁` is torsion free, then the
elements `n : N` with `1 ⊗ₜ n` in the real span `(N₁)_ℝ = N₁.baseChange ℝ ⊆ ℝ ⊗[ℤ] N` are exactly
the elements of `N₁`: `N ∩ (N₁)_ℝ = N₁`. -/
@[mmp "lem_tsr_ak_saturated_sublattice"]
public theorem comap_baseChange_real_eq_of_isTorsionFree_quotient {N : Type*} [AddCommGroup N]
    (N₁ : Submodule ℤ N) [Module.IsTorsionFree ℤ (N ⧸ N₁)] :
    ((N₁.baseChange ℝ).restrictScalars ℤ).comap (TensorProduct.mk ℤ ℝ N 1) = N₁ := by
  ext n
  constructor
  · intro h
    have h1 : (1 : ℝ) ⊗ₜ[ℤ] n ∈ N₁.baseChange ℝ := h
    have hex := lTensor_exact ℝ (LinearMap.exact_subtype_mkQ N₁) N₁.mkQ_surjective
    obtain ⟨y, hy⟩ := h1
    have h2 : (LinearMap.lTensor ℝ N₁.mkQ) ((1 : ℝ) ⊗ₜ[ℤ] n) = 0 :=
      (hex _).2 ⟨y, hy⟩
    rw [LinearMap.lTensor_tmul] at h2
    have hinj : Function.Injective (LinearMap.rTensor (N ⧸ N₁) (Algebra.linearMap ℤ ℝ)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℤ ℝ).injective_int
    have h3 : (1 : ℤ) ⊗ₜ[ℤ] (N₁.mkQ n) = 0 := by
      apply hinj
      simpa using h2
    have h4 := congrArg (TensorProduct.lid ℤ (N ⧸ N₁)) h3
    simpa using h4
  · intro h
    exact Submodule.tmul_mem_baseChange_of_mem _ h

end MMP

end
