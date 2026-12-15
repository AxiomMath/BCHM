module
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.Analysis.Convex.RationalCone.ToricMonoid

/-!
# Projective subdivisions

Let `R` be a commutative ring, `𝕜` a linearly ordered commutative ring which is an `R`-algebra, `M`
and `N` two `R`-modules, and `p : M →ₗ[R] N →ₗ[R] R` a pairing, written
`⟨a, u⟩ = pairingBaseChange 𝕜 p (1 ⊗ₜ a) u` for `a ∈ M` and `u ∈ 𝕜 ⊗[R] N`. Let `σ` be a pointed
cone in `𝕜 ⊗[R] N`. For a nonempty finite set `A ⊆ M` with order function
`ψ_A(u) = min_{a ∈ A} ⟨a, u⟩` (`orderFunction`), the set `linearitySubdivision` of `σ` for `A`
consists of the faces of the cones `σ_a = {u ∈ σ | ⟨a, u⟩ = ψ_A(u)}`, `a ∈ A`.

A set `S` of pointed cones in `𝕜 ⊗[R] N` which is a fan with support `σ` is a *projective
subdivision* of `σ` if it is the linearity subdivision of `σ` (`linearitySubdivision`) for a
nonempty finite set `A ⊆ M` every element of which pairs nonnegatively with every element of `σ`,
that is `A ⊆ toricMonoid 𝕜 p σ`.

## Main definitions

* `IsProjectiveSubdivision p σ S`: for a pairing `p : M →ₗ[R] N →ₗ[R] R` and a pointed cone
  `σ ⊆ 𝕜 ⊗[R] N`, the set `S` of pointed cones is a fan (`IsFan p S`) with support `σ` and is the
  linearity subdivision (`linearitySubdivision`) of `σ` for a nonempty finite set
  `A ⊆ toricMonoid 𝕜 p σ`.

## Implementation notes

The predicate records that `S` is a subdivision of `σ` together with its projectivity, so that
"`S` is a projective subdivision of `σ`" is a single hypothesis. The support of `S` is
`⋃ τ ∈ S, (τ : Set (𝕜 ⊗[R] N))`, as for `IsFan`. No hypothesis that `σ` is a strictly convex
rational polyhedral cone is built in; results about projective subdivisions of a cone assume it
separately. For a lattice `N`, the notion of [KKMS73] is the case `R = ℤ`, `𝕜 = ℝ`,
`M = Module.Dual ℤ N` and `p = LinearMap.id`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- For a pairing `p : M →ₗ[R] N →ₗ[R] R` and a pointed cone `σ` in `𝕜 ⊗[R] N`, a set `S` of
pointed cones in `𝕜 ⊗[R] N` is a *projective subdivision* of `σ` if it is a fan (`IsFan p S`)
whose support is `σ`, and if it is the linearity subdivision of `σ` (`linearitySubdivision`) for
a nonempty finite set `A ⊆ M` every element of which pairs nonnegatively with every element of `σ`,
that is `A ⊆ toricMonoid 𝕜 p σ`. -/
@[mmp "def_tsr_projective_subdivision"]
public structure IsProjectiveSubdivision {R 𝕜 M N : Type*} [CommRing R] [CommRing 𝕜]
    [LinearOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R)
    (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[R] N))) :
    Prop where
  /-- A projective subdivision is a fan. -/
  isFan : IsFan p S
  /-- The support of a projective subdivision of `σ` is `σ`. -/
  iUnion_eq : ⋃ τ ∈ S, (τ : Set (𝕜 ⊗[R] N)) = σ
  /-- There is a nonempty finite set `A` of elements of `M` pairing nonnegatively with every
  element of `σ` such that `S` is the linearity subdivision of `σ` for `A`
  (`linearitySubdivision`). -/
  exists_eq_linearitySubdivision : ∃ (A : Finset M) (hA : A.Nonempty),
    (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[R] N)) ∧ S = linearitySubdivision 𝕜 p σ A hA

end MMP

end
