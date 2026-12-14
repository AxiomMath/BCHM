module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra

/-!
# Rational polyhedra in Euclidean space

Fix a natural number `r`. A *rational affine function* on `ℝ^r` is a map
`x ↦ c₀ + ∑_{j=1}^r cⱼ xⱼ` with coefficients `c₀, …, c_r ∈ ℚ`. A subset `P ⊆ ℝ^r` is a
*rational polyhedron* if there are natural numbers `e` and `q` and rational affine functions
`λ₁, …, λₑ, μ₁, …, μ_q` such that
`P = {x ∈ ℝ^r | λᵢ(x) = 0 for 1 ≤ i ≤ e, μₖ(x) ≥ 0 for 1 ≤ k ≤ q}`.

## Main definitions

* `IsRationalPolyhedron`: the predicate that `P ⊆ ℝ^r` is a rational polyhedron.

## Implementation notes

The space `ℝ^r` is `Fin r → ℝ`. A rational affine function is recorded by its coefficient data
`(c, c₀) : (Fin r → ℚ) × ℚ` and evaluated by `Fourfold.ratAffineForm`; the equations `λᵢ` and the
inequalities `μₖ` are each given by a `Finset` of such data. `IsRationalPolyhedron` is a
transparent abbreviation of `Fourfold.IsRationalPolyhedron`, so every result about
`Fourfold.IsRationalPolyhedron`, for instance about `Fourfold.rationalAffineHull`, applies
verbatim.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Definition 3.7.1
-/

namespace MMP

/-- A subset `P ⊆ ℝ^r` is a *rational polyhedron* if there are finitely many rational affine
functions `λ₁, …, λₑ, μ₁, …, μ_q : ℝ^r → ℝ`, each `x ↦ ∑ⱼ cⱼ xⱼ + c₀` with `cⱼ ∈ ℚ`, such that
`P = {x | λᵢ(x) = 0 for all i, μₖ(x) ≥ 0 for all k}`. -/
@[mmp "def_bcv_rational_polyhedron_euclidean"]
public abbrev IsRationalPolyhedron {r : ℕ} (P : Set (Fin r → ℝ)) : Prop :=
  MMP.Fourfold.IsRationalPolyhedron P

end MMP
