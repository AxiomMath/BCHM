module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import MMP.Attr

/-!
# Rational affine subspaces

Let `ι` be a type. A subset `V` of `ι → ℝ` is a *rational affine subspace* if there are a natural
number `p` and rational vectors `d₀, d₁, …, d_p : ι → ℚ` such that
`V = {d₀ + t₁ d₁ + ⋯ + t_p d_p | t₁, …, t_p ∈ ℝ}`. For `r : ℕ`, taking `ι = Fin r` gives the
rational affine subspaces of the Euclidean space `ℝ^r`.

## Main definitions

* `IsRationalAffineSubspace`: the predicate that a subset of `ι → ℝ` equals
  `{d₀ + ∑ᵢ tᵢ dᵢ | t ∈ ℝ^p}` for some `p : ℕ` and rational vectors `d₀, d₁, …, d_p : ι → ℚ`.

## Implementation notes

Rational vectors are functions `ι → ℚ`, entering `ι → ℝ` coordinatewise through the cast
`ℚ → ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.7.1
-/

@[expose] section

namespace MMP.BCHM

variable {ι : Type*}

/-- A subset `V ⊆ ℝ^ι` is a *rational affine subspace* if there are `p : ℕ` and rational vectors
`d₀, d₁, …, d_p ∈ ℚ^ι` with `V = {d₀ + ∑ᵢ tᵢ dᵢ | t ∈ ℝ^p}`. -/
@[mmp "def_bcv_rational_affine_subspace_euclidean"]
public def IsRationalAffineSubspace (V : Set (ι → ℝ)) : Prop :=
  ∃ (p : ℕ) (d₀ : ι → ℚ) (d : Fin p → ι → ℚ),
    V = Set.range fun t : Fin p → ℝ => (fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)

end MMP.BCHM

end
