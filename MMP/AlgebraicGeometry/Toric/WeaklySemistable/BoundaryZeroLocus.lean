module
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponentRay

/-!
# The boundary of a weakly semistable cone is cut out by the boundary monomial

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone and let `φ : N → ℤ^k` be such that `(σ, φ)` is a weakly semistable cone, so that
`φ(v_ρ) = e_{j(ρ)}` for the primitive generator `v_ρ` of every ray `ρ ∈ σ(1)`. The exponent
`ψ = φ^*(e₁* + ⋯ + e_k*)` of the boundary monomial then pairs to `⟨ψ, v_ρ⟩ = 1` with every
primitive ray generator. Hence `ψ ∈ P_σ = σ^∨ ∩ M`, and the toric boundary `∂X_σ` of
`X_σ = Spec ℂ[P_σ]` is the zero locus `V(χ^ψ)` of the character `χ^ψ`.

## Main results

* `PointedCone.IsWeaklySemistable.support_toricBoundary_eq_zeroLocus`: for a weakly semistable
  cone `(σ, φ)` with `σ` salient and rational polyhedral, the character `χ^ψ` of the boundary
  monomial exponent `ψ = boundaryMonomialExponent φ` lies in `k[P_σ]`, and the support of
  `toricBoundary k 𝕜 p σ` is `PrimeSpectrum.zeroLocus {χ^ψ}`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k`, `ℝ` by an arbitrary
linearly ordered field `𝕜`, and the lattices are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free. The boundary monomial exponent
`boundaryMonomialExponent φ` is a functional on `N`; the lattice point `ψ : M` is any element whose
functional `p ψ` is it. For the evaluation pairing `p = LinearMap.id` on `Module.Dual ℤ N` one
takes `ψ = boundaryMonomialExponent φ` and the hypothesis is `rfl`.

The character `χ^ψ = AddMonoidAlgebra.of' k M ψ` lies in `k[P_σ] = supportedSubalgebra k P_σ`;
this membership is part of the conclusion, and the zero locus is taken of `χ^ψ` as an element
of `k[P_σ]`. The set `∂X_σ` is the support of the ideal sheaf `toricBoundary k 𝕜 p σ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

/-- Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral,
and let `ψ ∈ M` correspond to the boundary monomial exponent `boundaryMonomialExponent φ` under the
pairing. Then the character `χ^ψ` lies in `k[P_σ]`, and the toric boundary `∂X_σ` is its zero
locus `V(χ^ψ)` in `X_σ`. -/
@[mmp "lem_tsr_ws_boundary_zero_locus"]
public theorem PointedCone.IsWeaklySemistable.support_toricBoundary_eq_zeroLocus
    {k : Type*} [CommRing k] {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι]
    [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ) :
    ∃ hχ : AddMonoidAlgebra.of' k M ψ ∈
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p σ)) =
        PrimeSpectrum.zeroLocus
          {(⟨AddMonoidAlgebra.of' k M ψ, hχ⟩ :
            supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))} := by
  classical
  have h1 : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → p ψ v = 1 := by
    intro ρ v hρ hv hρv
    rw [hψ]
    exact hws.boundaryMonomialExponent_apply_eq_one hρ hv hρv
  have hm : ψ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
    have := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
    have h2 : ψ ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : Set M) := by
      rw [this]
      intro ρ hρ v hv hρv
      rw [h1 ρ v hρ hv hρv]; exact zero_le_one
    exact h2
  refine ⟨?_, ?_⟩
  · rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)
  · exact PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus p hσ hσs hm
      (fun ρ v hρ hv hρv => (h1 ρ v hρ hv hρv).ge)

end MMP

end
