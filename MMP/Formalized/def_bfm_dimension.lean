module
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import MMP.Attr

/-!
# Dimension of a subset of a vector space

The dimension of a nonempty subset `S` of a real vector space `E` is read off from its affine
span `aff(S)`, the set of finite affine combinations `∑ᵢ tᵢ sᵢ` with `sᵢ ∈ S` and `∑ᵢ tᵢ = 1`.
When `aff(S)` is finite-dimensional, `aff(S) = s₀ + L` for any `s₀ ∈ S` and a finite-dimensional
linear subspace `L ⊆ E`, and the *dimension* of `S` is `dim S = dim_ℝ L`. The subspace `L` is the
direction of `affineSpan ℝ S`, which is `vectorSpan ℝ S` (`direction_affineSpan`), so
`dim S = finrank ℝ (vectorSpan ℝ S)`.

## Main definitions

* `BCHM.affineDim`: the dimension `finrank k (vectorSpan k S)` of a subset `S` of an affine space
  over `k`.

## Implementation notes

`BCHM.affineDim` is stated for a subset of any affine space `P` over any ring `k`; the dimension
`dim S` of a subset `S` of a real vector space `E` is the case `k = ℝ`, `P = E`.

`BCHM.affineDim` is total: when `S` is empty, or its affine span is infinite-dimensional, the value
is `0` (the `Module.finrank` convention). For nonempty `S` it agrees with Mathlib's
`AffineSubspace.finDim (affineSpan k S)` (`AffineSubspace.finDim_eq_finrank`).

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

@[expose] section

namespace MMP.BCHM

variable (k : Type*) {V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The *dimension* of a subset `S` of an affine space over `k`: the dimension of the direction
`vectorSpan k S` of its affine span. For nonempty `S` with finite-dimensional affine span
`s₀ + L` this is `dim_k L`. -/
@[mmp "def_bfm_dimension"]
public noncomputable abbrev affineDim (S : Set P) : ℕ :=
  Module.finrank k (vectorSpan k S)

end MMP.BCHM

end
