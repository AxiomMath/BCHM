module
public import MMP.Formalized.def_tsr_order_function
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Intersections of linearity cones

Let `σ` be a pointed cone in `𝕜 ⊗[R] N`, `p : M →ₗ[R] N →ₗ[R] R` a pairing and `A` a nonempty
finite subset of `M`, with order function `ψ_A = orderFunction 𝕜 p A hA`, so that
`ψ_A u = min_{c ∈ A} ⟨1 ⊗ₜ c, u⟩` for the pairing `⟨·, ·⟩ = pairingBaseChange 𝕜 p`. For `a ∈ M`
the linearity cone of `a` is `σ_a = {u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = ψ_A u}`, the set underlying a cone of
`linearitySubdivision 𝕜 p σ A hA`. For `a, b ∈ M` the linearity cones meet along a hyperplane:
`σ_a ∩ σ_b = σ_a ∩ (b - a)^⊥`, where `(b - a)^⊥ = {u | ⟨1 ⊗ₜ (b - a), u⟩ = 0}`.

## Main results

* `setOf_mem_and_pairingBaseChange_eq_orderFunction_inter`: the identity
  `σ_a ∩ σ_b = σ_a ∩ (b - a)^⊥` of subsets of `𝕜 ⊗[R] N`.

## Implementation notes

In [KKMS73] the cone `σ` is a strictly convex rational polyhedral cone in `ℝ ⊗[ℤ] N` for a
lattice `N`, and `a, b ∈ A`. The identity is purely set-theoretic, so it is stated here for every
pointed cone `σ` over a linearly ordered commutative ring `𝕜`, a commutative semiring `R` in place
of `ℤ`, every nonempty finite `A` and all `a, b ∈ M`; `M` is an additive group so that `b - a` is
defined.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- For a pointed cone `σ` in `𝕜 ⊗[R] N`, a nonempty finite set `A ⊆ M` and `a, b ∈ M`, the set
of `u ∈ σ` with `pairingBaseChange 𝕜 p (1 ⊗ₜ a) u = orderFunction 𝕜 p A hA u` and
`pairingBaseChange 𝕜 p (1 ⊗ₜ b) u = orderFunction 𝕜 p A hA u` is the set of `u ∈ σ` with
`pairingBaseChange 𝕜 p (1 ⊗ₜ a) u = orderFunction 𝕜 p A hA u` and
`pairingBaseChange 𝕜 p (1 ⊗ₜ (b - a)) u = 0`. -/
@[mmp "lem_tsr_sub_linearity_cones_meet"]
public theorem setOf_mem_and_pairingBaseChange_eq_orderFunction_inter
    {R 𝕜 M N : Type*} [CommSemiring R] [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (A : Finset M)
    (hA : A.Nonempty) (a b : M) :
    {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} ∩
        {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] b) u = orderFunction 𝕜 p A hA u} =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} ∩
        {u | pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] (b - a)) u = 0} := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, TensorProduct.tmul_sub, map_sub,
    LinearMap.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨⟨h1, h2⟩, h3.trans h2.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3.trans h2⟩

end MMP

end
