module
public import MMP.Analysis.Convex.RationalCone.ExposedFace

/-!
# Rays of a cone

Let `N` be a lattice with dual lattice `M = Hom(N, ℤ)`, and let `⟨m, u⟩` denote the ℝ-bilinear
extension of the evaluation pairing `M × N → ℤ` to `ℝ ⊗[ℤ] M` and `ℝ ⊗[ℤ] N`. For a convex cone
`σ ⊆ ℝ ⊗[ℤ] N`, a *face* of `σ` is a subset `σ ∩ {u : ⟨m, u⟩ = 0}` for some `m ∈ ℝ ⊗[ℤ] M` with
`⟨m, u⟩ ≥ 0` for all `u ∈ σ`, and a *ray* of `σ` is a face of `σ` whose linear span has dimension
one. The set of rays of `σ` is written `σ(1)`.

More generally, let `R` be a commutative semiring, `A` an ordered commutative semiring that is an
`R`-algebra, and `p : M →ₗ[R] N →ₗ[R] R` an `R`-bilinear pairing of `R`-modules `M` and `N`, with
`A`-bilinear extension `⟨m, u⟩` to `A ⊗[R] M` and `A ⊗[R] N`. For pointed cones `ρ` and `σ` in
`A ⊗[R] N`, `PointedCone.IsRayOf p ρ σ` says that `PointedCone.IsExposedFaceOf p ρ σ` holds, that
is `ρ = σ ∩ {u : ⟨m, u⟩ = 0}` for some `m ∈ A ⊗[R] M` with `⟨m, u⟩ ≥ 0` for all `u ∈ σ`, and that
the `A`-linear span of `ρ` has rank one.

## Main definitions

* `PointedCone.IsRayOf`: for a pairing `p : M →ₗ[R] N →ₗ[R] R` and pointed cones `ρ σ` in
  `A ⊗[R] N`, the cone `ρ` is a face of `σ` (in the sense of `PointedCone.IsExposedFaceOf`) whose
  linear span has rank one.

## Implementation notes

A ray `ρ` of `σ` satisfies `Module.finrank A (Submodule.span A ρ) = 1`. Since `Module.finrank` is
`0` for a module of infinite rank, a pointed cone whose linear span has infinite rank is not a ray.

The set of rays `σ(1)` is `{ρ | PointedCone.IsRayOf p ρ σ}`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §1.2
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- A pointed cone `ρ ⊆ A ⊗[R] N` is a *ray* of the pointed cone `σ ⊆ A ⊗[R] N`, with respect to a
pairing `p : M →ₗ[R] N →ₗ[R] R`, if `PointedCone.IsExposedFaceOf p ρ σ` holds and the linear span
of `ρ` has rank one. For a lattice `N` with dual lattice `M`, `R = ℤ`, `A = ℝ` and `p` the
evaluation pairing, `IsRayOf p ρ σ` says that `ρ` is a ray of the cone `σ ⊆ ℝ ⊗[ℤ] N`, and the set
`σ(1)` of rays of `σ` is `{ρ | IsRayOf p ρ σ}`. -/
@[mmp "def_tsr_ray"]
public def PointedCone.IsRayOf {A : Type*} [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (ρ σ : _root_.PointedCone A (A ⊗[R] N)) : Prop :=
  PointedCone.IsExposedFaceOf p ρ σ ∧
    Module.finrank A (Submodule.span A (ρ : Set (A ⊗[R] N))) = 1

end MMP

end
