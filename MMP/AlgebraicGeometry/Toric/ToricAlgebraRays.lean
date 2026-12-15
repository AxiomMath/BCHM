module
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra

/-!
# The toric algebra of a cone as an intersection

Let `N` be a lattice with dual lattice `M`, and let `σ ⊆ N_ℝ` be a cone, that is a strictly convex
rational polyhedral cone. The semigroup algebra `ℂ[P_σ] ⊆ ℂ[M]` of the monoid `P_σ = σ^∨ ∩ M`
consists of `0` together with the nonzero `f ∈ ℂ[M]` with `v_ρ(f) ≥ 0` for every ray `ρ ∈ σ(1)`,
where `v_ρ(f) = min {⟨m, v_ρ⟩ | m ∈ supp f}` is the monomial valuation of the primitive generator
`v_ρ` of `ρ`. Indeed `v_ρ(f) ≥ 0` for all `ρ` says that every `m` in the support of `f` pairs
nonnegatively with every `v_ρ`, which describes `P_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.coe_supportedSubalgebra_toricMonoid_eq_setOf_isRayOf`:
  for a strictly convex rational polyhedral cone `σ`,
  `k[P_σ] = {f ∈ k[M] : v_ρ(f) ≥ 0 for all ρ ∈ σ(1)}`.

## Implementation notes

The coefficient field `ℂ` is generalized to any commutative semiring `k`, and `N_ℝ` to the base
change `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`; the lattices are a finite free `ℤ`-module `N`
and a module `M` paired with it perfectly by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`.

On `k[M]` the monomial valuation `v_u` is `AddMonoidAlgebra.infDegree` for the degree function
`m ↦ (p m u : WithTop ℤ)`, the restriction of `monomialValuation` to `k[M]`. Its value at `f = 0`
is `⊤ ≥ 0`, so `f = 0` satisfies every condition `v_ρ(f) ≥ 0` and needs no separate case.

The primitive generator `v_ρ` is described by its defining property, as in
`PointedCone.IsRayOf.existsUnique_primitive_generator`: `v ∈ N` with `ρ ∩ N = {k v : k ∈ ℕ}` and
`ρ = 𝕜_{≥0} v`. The condition is imposed on every such `v`, of which there is exactly one.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct

public section

namespace MMP

/-- For a strictly convex rational polyhedral cone `σ ⊆ N_ℝ`, the semigroup algebra `k[P_σ]` of
`P_σ = σ^∨ ∩ M` consists of the `f ∈ k[M]` with `v_ρ(f) ≥ 0` for every ray `ρ ∈ σ(1)`, where
`v_ρ(f)` is the minimum of `⟨m, v_ρ⟩` over the support of `f` (and `⊤` for `f = 0`), and
`v_ρ ∈ N` is the primitive generator of `ρ`. -/
@[mmp "lem_tsr_toric_algebra_intersection"]
public theorem PointedCone.IsRationalPolyhedral.coe_supportedSubalgebra_toricMonoid_eq_setOf_isRayOf
    (k : Type*) [CommSemiring k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
        Set (AddMonoidAlgebra k M)) =
      {f | ∀ ρ, PointedCone.IsRayOf p ρ σ → ∀ v : N,
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} →
        0 ≤ f.infDegree (fun m => ((p m v : ℤ) : WithTop ℤ))} := by
  have hdesc := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
  ext f
  have hmem : f ∈ (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
      Set (AddMonoidAlgebra k M)) ↔ ∀ m ∈ f.coeff.support,
        m ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : Set M) := by
    simp [supportedSubalgebra, AddMonoidAlgebra.mem_supported, Set.subset_def]
  rw [hmem, hdesc]
  simp only [Set.mem_setOf_eq, AddMonoidAlgebra.infDegree]
  constructor
  · intro h ρ hρ v h1 h2
    refine Finset.le_inf (fun m hm => ?_)
    exact_mod_cast h m hm ρ hρ v h1 h2
  · intro h m hm ρ hρ v h1 h2
    have := (Finset.le_inf_iff.mp (h ρ hρ v h1 h2)) m hm
    exact_mod_cast this

end MMP

end
