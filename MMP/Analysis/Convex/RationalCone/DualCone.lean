module
public import MMP.LinearAlgebra.LatticePairing
public import Mathlib.Geometry.Convex.Cone.Dual

/-!
# Dual cones in real tensor products of a lattice and its dual

Let `N` be a free abelian group of finite rank with dual `M = Module.Dual ℤ N`, write
`N_ℝ = ℝ ⊗[ℤ] N` and `M_ℝ = ℝ ⊗[ℤ] M`, and let `⟨m, u⟩ : M_ℝ × N_ℝ → ℝ` be the `ℝ`-bilinear
extension of the evaluation pairing `M × N → ℤ`, so that `⟨a ⊗ₜ m, b ⊗ₜ n⟩ = a * b * m n`. The
*dual cone* of a subset `σ ⊆ N_ℝ` is `σ^∨ = {m ∈ M_ℝ : ⟨m, u⟩ ≥ 0 for all u ∈ σ}`, and the dual
cone of a subset `C ⊆ M_ℝ` is `C^∨ = {u ∈ N_ℝ : ⟨m, u⟩ ≥ 0 for all m ∈ C}`. Both are convex cones
containing `0`.

## Main definitions

* `dualConeBaseChange`: for an `R`-bilinear pairing `p : M →ₗ[R] N →ₗ[R] R` with `A`-bilinear
  extension `⟨·, ·⟩ : A ⊗[R] M → A ⊗[R] N → A` and a set `s ⊆ A ⊗[R] M`, the pointed cone of all
  `u ∈ A ⊗[R] N` with `0 ≤ ⟨m, u⟩` for every `m ∈ s`.

## Implementation notes

The definition is an abbreviation for `PointedCone.dual` of the `A`-bilinear extension of `p`, so
`PointedCone.mem_dual` and the rest of Mathlib's API for dual cones apply to it directly. With
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` the identity map of `M = Module.Dual ℤ N` and `A = ℝ`, the dual cone
`C^∨ ⊆ N_ℝ` of `C ⊆ M_ℝ` is `dualConeBaseChange ℝ p C`, and the dual cone `σ^∨ ⊆ M_ℝ` of
`σ ⊆ N_ℝ` is `dualConeBaseChange ℝ p.flip σ`, as the extension of `p.flip` maps `(u, m)` to
`⟨m, u⟩`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, American Mathematical Society, 2011
* W. Fulton, *Introduction to Toric Varieties*, Princeton University Press, 1993
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Given an `R`-bilinear pairing `p : M →ₗ[R] N →ₗ[R] R`, let `⟨·, ·⟩ : A ⊗[R] M → A ⊗[R] N → A`
be its `A`-bilinear extension, with `⟨a ⊗ₜ m, b ⊗ₜ n⟩ = a * b * p m n`. The dual cone of a subset
`s ⊆ A ⊗[R] M` is the pointed cone of all `u ∈ A ⊗[R] N` with `0 ≤ ⟨m, u⟩` for every `m ∈ s`. -/
@[mmp "def_tsr_dual_cone"]
public noncomputable abbrev dualConeBaseChange (A : Type*) [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R) (s : Set (A ⊗[R] M)) :
    PointedCone A (A ⊗[R] N) :=
  PointedCone.dual (pairingBaseChange A p) s

end MMP

end
