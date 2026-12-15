module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeContainsToricDivisor
public import MMP.Analysis.Convex.RationalCone.PrimitiveRayGenerator

/-!
# The toric boundary is cut out by an interior monomial

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone with monoid `P_σ = σ^∨ ∩ M`, and let `m₀ ∈ P_σ` satisfy `⟨m₀, v_ρ⟩ ≥ 1` for the primitive
generator `v_ρ` of every ray `ρ ∈ σ(1)`. Then the toric boundary `∂X_σ` of
`X_σ = Spec ℂ[P_σ]` is, as a set, the zero locus `V(χ^{m₀})` of the character `χ^{m₀}`.

Indeed, for every ray `ρ` one has `⟨m₀, v_ρ⟩ ≠ 0`, so `χ^{m₀}` lies in the orbit ideal `𝔭_{σ,ρ}`
and the toric divisor `D_ρ = V(𝔭_{σ,ρ})` lies in `V(χ^{m₀})`. Conversely every prime containing
`χ^{m₀}` contains some `𝔭_{σ,ρ}`, hence lies in `D_ρ`. So `V(χ^{m₀}) = ⋃_ρ D_ρ = ∂X_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus`: for a salient rational
  polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and `m₀ ∈ toricMonoid 𝕜 p σ` pairing to at least `1` with every
  primitive ray generator, the support of `toricBoundary k 𝕜 p σ` is
  `PrimeSpectrum.zeroLocus {χ^{m₀}}`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; the lattices are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free. The set `∂X_σ` is the support of the ideal
sheaf `toricBoundary k 𝕜 p σ`. The character `χ^{m₀} = AddMonoidAlgebra.of' k M m₀` is viewed as
an element of `k[P_σ] = supportedSubalgebra k P_σ`, which is possible since `m₀ ∈ P_σ`. The
primitive generator `v_ρ` of a ray `ρ` is recorded by its defining property, as in
`PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators`.

Salience of `σ` is needed: for the half-plane `σ = {y ≥ 0} ⊆ ℝ²` there are no rays, so `∂X_σ` is
empty, while `m₀ = (0, 1) ∈ P_σ` satisfies the ray condition vacuously and
`V(χ^{m₀}) ≅ 𝔾_m × {0}` is not empty.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §3.2
* W. Fulton, *Introduction to Toric Varieties*, §3.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

/-- **The toric boundary is `V(χ^{m₀})`.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral
cone and let `m₀ ∈ P_σ` satisfy `1 ≤ ⟨m₀, v_ρ⟩` for the primitive generator `v_ρ` of every ray `ρ`
of `σ`. Then the toric boundary `∂X_σ` is the zero locus of the character `χ^{m₀}` in `X_σ`. -/
@[mmp "lem_tsr_toric_boundary_monomial"]
public theorem PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m₀ : M} (hm₀ : m₀ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v) :
    ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p σ)) =
      PrimeSpectrum.zeroLocus
        {(⟨AddMonoidAlgebra.of' k M m₀, by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₀)⟩ :
          supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))} := by
  classical
  set χ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.of' k M m₀, by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₀)⟩
  apply Set.Subset.antisymm
  · change closure _ ⊆ _
    refine closure_minimal ?_ (PrimeSpectrum.isClosed_zeroLocus _)
    refine Set.iUnion₂_subset fun ρ hρ => ?_
    obtain ⟨v, hv1, hv2⟩ := (PointedCone.IsRayOf.existsUnique_primitive_generator
      (p := p) hσ hσs hρ).exists
    have h1 := hray ρ v hρ hv1 hv2
    refine PrimeSpectrum.zeroLocus_anti_mono ?_
    rw [Set.singleton_subset_iff]
    refine Ideal.subset_span ⟨m₀, ⟨hm₀, (1 : 𝕜) ⊗ₜ[ℤ] v, ?_, ?_⟩, rfl⟩
    · rw [hv2]; exact Submodule.subset_span rfl
    · have : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] m₀) =
          ((p m₀ v : ℤ) : 𝕜) := by simp
      rw [this]
      have : (0 : ℤ) < p m₀ v := by omega
      exact_mod_cast this.ne'
  · intro q hq
    haveI : q.asIdeal.IsPrime := q.isPrime
    have hχq : χ ∈ q.asIdeal := hq (Set.mem_singleton _)
    obtain ⟨ρ, hρ, hle⟩ := PointedCone.IsRationalPolyhedral.exists_isRayOf_orbitIdeal_le
      (k := k) p hσ hσs (q := q.asIdeal) ⟨χ, hχq, rfl⟩
    exact subset_closure (Set.mem_iUnion₂.2 ⟨ρ, hρ, hle⟩)

end MMP

end
