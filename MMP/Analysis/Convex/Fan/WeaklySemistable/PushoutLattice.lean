module
public import Mathlib
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# The pushout lattice of a weakly semistable cone

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone (`PointedCone.IsWeaklySemistable`), with dual
lattice `M`, and let `h = (h_{jl})` be a `k × k'` integer matrix, defining `h : ℤ^k → ℤ^{k'}`,
`h(a)_l = ∑_j a_j h_{jl}`. The *pushout lattice* of `(σ, φ)` along `h` is the abelian group
`M_h = (M ⊕ ℤ^{k'}) / {(φ^* a, -h(a)) : a ∈ ℤ^k}`,
the pushout of `φ^* : ℤ^k → M` and `h : ℤ^k → ℤ^{k'}`; the class of `(m, c)` is written `[m, c]`.

## Main definitions

* `pushoutLattice p φ h`: the pushout lattice `M_h`.

## Implementation notes

The pairing between `M` and `N` is `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, as in `PointedCone.IsWeaklySemistable`;
`ℤ^k` is `ι → ℤ`, identified with its own dual through the standard basis, so `φ^* a` is the
element `m` of `M` with `p m v = a ⬝ᵥ φ v` for every `v : N`, and `h(a)` is `a ᵥ* h`. The relations
are therefore spanned by the pairs `(m, -(a ᵥ* h))` with `p m = (a ⬝ᵥ φ ·)`. When `p` is a perfect
pairing (`p.IsPerfPair`) such an `m` exists and is unique, and the relations are exactly
`{(φ^* a, -h(a))}`; without it the definition still makes sense, and also divides out the kernel of
`p`. The class `[m, c]` is `Submodule.Quotient.mk (m, c)`.

The quotient depends only on `φ` and `h`, not on the cone `σ`, and `h` may be an arbitrary integer
matrix.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open Matrix

@[expose] public section

namespace MMP

/-- The *pushout lattice* `M_h = (M ⊕ ℤ^{k'}) / {(φ^* a, -h(a)) : a ∈ ℤ^k}` of
`φ : N →ₗ[ℤ] (ι → ℤ)` along an integer matrix `h : Matrix ι κ ℤ`, where `φ^* a ∈ M` is the element
with `p (φ^* a) v = a ⬝ᵥ φ v` for all `v : N` and `h(a) = a ᵥ* h`. The class `[m, c]` of
`(m, c) : M × (κ → ℤ)` is `Submodule.Quotient.mk (m, c)`. -/
@[mmp "def_tsr_ws_pushout_lattice"]
public abbrev pushoutLattice {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) : Type _ :=
  (M × (κ → ℤ)) ⧸ Submodule.span ℤ
    {x : M × (κ → ℤ) | ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h)}

end MMP

end
