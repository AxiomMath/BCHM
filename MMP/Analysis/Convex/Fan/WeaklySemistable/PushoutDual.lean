module
public import Mathlib
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# The pushout dual of a linear map along a matrix

Let `R` be a commutative semiring, `N` an `R`-module, `ι` and `κ` index types with `κ` finite,
`φ : N →ₗ[R] (ι → R)` a linear map and `h : Matrix ι κ R` a matrix. The *pushout dual* of `φ`
along `h` is the submodule `{(n, c) ∈ N × (κ → R) : φ n = h *ᵥ c}` of `N × (κ → R)`, the fibre
product of `φ` and `Matrix.mulVecLin h`.

## Main definitions

* `pushoutDual`: the submodule of `N × (κ → R)` of pairs `(n, c)` with `φ n = h *ᵥ c`.

## Implementation notes

In weak semistable reduction the pushout dual is formed over `R = ℤ` with `ι = Fin k` and
`κ = Fin k'` for `k k' : ℕ`, where `N` is a lattice, `h` has nonnegative entries and
`φ : N →ₗ[ℤ] (Fin k → ℤ)` satisfies `PointedCone.IsWeaklySemistable p σ φ` for a pointed cone `σ`
in `ℝ ⊗[ℤ] N` and a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` of a lattice `M` with `N`. The submodule
involves neither `σ`, nor `p`, nor the signs of the entries of `h`, so `pushoutDual` is stated for
an arbitrary commutative semiring `R`, an arbitrary index type `ι` and an arbitrary matrix `h`.

`pushoutDual φ h` is the `LinearMap.eqLocus` of `φ ∘ₗ LinearMap.fst R N (κ → R)` and
`h.mulVecLin ∘ₗ LinearMap.snd R N (κ → R)`, so membership is characterised by
`LinearMap.mem_eqLocus`. The projections of `pushoutDual φ h` to `N` and to `κ → R` are
`LinearMap.fst R N (κ → R) ∘ₗ (pushoutDual φ h).subtype` and
`LinearMap.snd R N (κ → R) ∘ₗ (pushoutDual φ h).subtype`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, arXiv:alg-geom/9707012
-/

@[expose] public section

namespace MMP

/-- The *pushout dual* of a linear map `φ : N →ₗ[R] (ι → R)` along a matrix `h : Matrix ι κ R`:
the submodule of `N × (κ → R)` of pairs `(n, c)` with `φ n = h *ᵥ c`, the fibre product of `φ` and
`h.mulVecLin`. -/
@[mmp "def_tsr_ws_pushout_dual"]
public abbrev pushoutDual {R N ι κ : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
    [Fintype κ] (φ : N →ₗ[R] (ι → R)) (h : Matrix ι κ R) : Submodule R (N × (κ → R)) :=
  LinearMap.eqLocus (φ ∘ₗ LinearMap.fst R N (κ → R)) (h.mulVecLin ∘ₗ LinearMap.snd R N (κ → R))

end MMP

end
