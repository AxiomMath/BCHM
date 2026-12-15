module
public import MMP.Analysis.Convex.RationalCone.ExposedFace

/-!
# Fans

Let `N` be a lattice and write `N_ℝ = ℝ ⊗[ℤ] N`. A *fan* in `N_ℝ` is a finite set `Σ` of strictly
convex rational polyhedral cones in `N_ℝ` such that every face of a cone of `Σ` belongs to `Σ`, and
for all `τ, τ' ∈ Σ` the intersection `τ ∩ τ'` is a face of `τ` and a face of `τ'`. For a fan `Σ`,
the *support* of `Σ` is `|Σ| = ⋃_{τ ∈ Σ} τ`, the *rays* of `Σ` are the one-dimensional cones of
`Σ`, and `Σ(1)` is the set of rays of `Σ`. A fan `Σ` is a *subdivision* of a cone `σ` if `|Σ| = σ`.
A fan `Σ'` *refines* `Σ` if every cone of `Σ'` is contained in some cone of `Σ`. A cone `τ` is
*simplicial* if the primitive generators of the rays of `τ` are linearly independent in `N_ℝ`, and
*smooth* if the primitive generators of the rays of `τ` form part of a basis of `N`. A fan `Σ` is
*simplicial* if every cone of `Σ` is simplicial, and *smooth* if every cone of `Σ` is smooth.

## Main definitions

* `IsFan`: for a commutative ring `R`, an ordered commutative `R`-algebra `𝕜`, `R`-modules `M` and
  `N`, and a pairing `p : M →ₗ[R] N →ₗ[R] R`, a set `S` of pointed cones in `𝕜 ⊗[R] N` is a fan:
  `S` is finite, consists of salient rational polyhedral cones, is closed under taking faces, and
  any two cones of `S` meet in a common face.

## Implementation notes

A fan is a set `S : Set (PointedCone 𝕜 (𝕜 ⊗[R] N))` with `S.Finite`, rather than a `Finset`, so
that fans given by a defining property need no decidability. A cone of `S` is a salient pointed
cone satisfying `PointedCone.IsRationalPolyhedral`; faces are `PointedCone.IsExposedFaceOf p`,
and the intersection of cones `τ` and `τ'` is the infimum `τ ⊓ τ'`, whose underlying set is
`τ ∩ τ'`. For a lattice `N` with dual lattice `M = Module.Dual ℤ N`, a fan in `N_ℝ` is a set `S`
with `IsFan p S` for `R = ℤ`, `𝕜 = ℝ` and `p = LinearMap.id : M →ₗ[ℤ] Module.Dual ℤ N`.

Support, rays, subdivisions, refinements, and smooth and simplicial fans are stated in terms of
`S`. The support of `S` is `⋃ τ ∈ S, (τ : Set (𝕜 ⊗[R] N))`, and the set of rays `S(1)` is
`{ρ ∈ S | Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[R] N))) = 1}`. A fan `S` is a
subdivision of a cone `σ` when `⋃ τ ∈ S, (τ : Set (𝕜 ⊗[R] N)) = σ`, and a fan `S'` refines `S`
when `∀ τ' ∈ S', ∃ τ ∈ S, τ' ≤ τ`. A fan `S` is smooth when `∀ τ ∈ S, PointedCone.IsSmooth τ`. A
cone `τ` is simplicial when `τ` is the conic hull of a finite linearly independent set, which is
`PointedCone.IsSimplicial τ`; since `τ` is the conic hull of the primitive generators of its rays,
`PointedCone.IsSimplicial τ` holds exactly when the primitive generators of the rays of `τ` are
linearly independent. A fan `S` is simplicial when `∀ τ ∈ S, PointedCone.IsSimplicial τ`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §3.1
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §1.4
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- A set `S` of pointed cones in `𝕜 ⊗[R] N` is a *fan*, with respect to a pairing
`p : M →ₗ[R] N →ₗ[R] R` defining faces, if `S` is finite, each member of `S` is a salient rational
polyhedral cone, every face of a cone of `S` lies in `S`, and the intersection `τ ⊓ τ'` of any two
cones of `S` is a face of both. For a lattice `N` with dual lattice `M`, `R = ℤ`, `𝕜 = ℝ` and `p`
the evaluation pairing, the sets `S` with `IsFan p S` are the fans in `ℝ ⊗[ℤ] N`. -/
@[mmp "def_tsr_fan"]
public structure IsFan {R 𝕜 M N : Type*} [CommRing R] [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) (S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[R] N))) : Prop where
  /-- A fan has finitely many cones. -/
  finite : S.Finite
  /-- Every cone of a fan is rational polyhedral. -/
  isRationalPolyhedral : ∀ τ ∈ S, PointedCone.IsRationalPolyhedral τ
  /-- Every cone of a fan is strictly convex. -/
  salient : ∀ τ ∈ S, (τ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient
  /-- Every face of a cone of a fan belongs to the fan. -/
  mem_of_isExposedFaceOf : ∀ τ ∈ S, ∀ τ', PointedCone.IsExposedFaceOf p τ' τ → τ' ∈ S
  /-- The intersection of two cones of a fan is a face of the first. -/
  isExposedFaceOf_inf_left : ∀ τ ∈ S, ∀ τ' ∈ S, PointedCone.IsExposedFaceOf p (τ ⊓ τ') τ
  /-- The intersection of two cones of a fan is a face of the second. -/
  isExposedFaceOf_inf_right : ∀ τ ∈ S, ∀ τ' ∈ S, PointedCone.IsExposedFaceOf p (τ ⊓ τ') τ'

end MMP

end
