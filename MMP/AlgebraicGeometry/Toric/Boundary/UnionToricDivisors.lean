module
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.Analysis.Convex.RationalCone.FiniteRays

/-!
# The toric boundary is the union of the toric divisors

Let `R` be a commutative semiring, let `M` and `N` be `R`-modules with a pairing
`p : M →ₗ[R] N →ₗ[R] R`, let `𝕜` be a linearly ordered `R`-algebra, and let `σ` be a rational
polyhedral cone in `𝕜 ⊗[R] N` whose set of rays is `σ(1)`. For a commutative ring `k`, let `X_σ`
(`affineToricVariety k 𝕜 p σ`) be the affine toric variety of `σ` over `k`. For each ray
`ρ ∈ σ(1)`, the toric divisor `D_ρ` (`toricDivisor`) is a closed subscheme of `X_σ`, and the toric
boundary `∂X_σ` (`toricBoundary`) is the reduced closed subscheme on the closure of
`⋃_{ρ ∈ σ(1)} D_ρ`. Since `σ(1)` is finite, this union is closed, so the underlying set of `∂X_σ`
is exactly `⋃_{ρ ∈ σ(1)} D_ρ`.

## Main results

* `PointedCone.IsRationalPolyhedral.coe_support_toricBoundary`: the support of
  `toricBoundary k 𝕜 p σ` is the union of the supports of the toric divisors
  `toricDivisor k 𝕜 p σ ρ` over the rays `ρ` of `σ`.

## Implementation notes

The only property of `σ` used is that it is rational polyhedral, which makes the set of rays finite
(`PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf`).
`PointedCone.IsRationalPolyhedral.coe_support_toricBoundary` holds for an arbitrary commutative
semiring `R`, linearly ordered `R`-algebra `𝕜` and commutative ring `k`; the classical setting is
`R = ℤ`, `𝕜 = ℝ`, `k = ℂ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

/-- For a rational polyhedral cone `σ`, the underlying set of the toric boundary `∂X_σ` is the
union of the toric divisors `D_ρ` over the rays `ρ ∈ σ(1)`. -/
@[mmp "lem_tsr_toric_boundary_union"]
public theorem PointedCone.IsRationalPolyhedral.coe_support_toricBoundary
    {R 𝕜 M N : Type*} [CommSemiring R] [CommSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (k : Type*) [CommRing k] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (p : M →ₗ[R] N →ₗ[R] R) :
    ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[R] N)))) =
      ⋃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (_ : PointedCone.IsRayOf p ρ σ),
        ((toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[R] N)) (ρ : Set (𝕜 ⊗[R] N))).support :
          Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[R] N)))) := by
  have hc : IsClosed (⋃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (_ : PointedCone.IsRayOf p ρ σ),
        ((toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[R] N)) (ρ : Set (𝕜 ⊗[R] N))).support :
          Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[R] N))))) :=
    (hσ.finite_setOf_isRayOf p).isClosed_biUnion fun ρ _ =>
      TopologicalSpace.Closeds.isClosed _
  rw [← hc.closure_eq]
  rfl

end MMP

end
