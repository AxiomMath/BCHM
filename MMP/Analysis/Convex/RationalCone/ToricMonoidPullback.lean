module
public import MMP.Analysis.Convex.RationalCone.ToricMonoid

/-!
# Pulling back lattice points of dual cones along a lattice map

Let `N`, `N'` be lattices with dual lattices `M`, `M'`, let `φ : N → N'` be a homomorphism, let
`φ^* : M' → M` be its dual map and let `φ_ℝ : N_ℝ → N'_ℝ` be its real extension, where
`N_ℝ = ℝ ⊗ N` and `N'_ℝ = ℝ ⊗ N'`. Let `σ ⊆ N_ℝ` and `σ' ⊆ N'_ℝ` with `φ_ℝ(σ) ⊆ σ'`. For
`τ ⊆ N_ℝ`, write `P_τ` for the set of `m ∈ M` with `⟨m, u⟩ ≥ 0` for all `u ∈ τ`, and similarly
for subsets of `N'_ℝ`. For `m' ∈ P_{σ'}` and `u ∈ σ` we have `⟨φ^* m', u⟩ = ⟨m', φ_ℝ u⟩ ≥ 0`, so
`φ^*` maps `P_{σ'}` into `P_σ`; in particular `φ^* A' ⊆ P_σ` for every `A' ⊆ P_{σ'}`.

In Lean, `ℝ` is replaced by an ordered commutative semiring `𝕜`, the lattices by modules over a
commutative semiring `R`, and the pairings by bilinear maps `p : M →ₗ[R] N →ₗ[R] R` and
`p' : M' →ₗ[R] N' →ₗ[R] R`; then `P_τ` is `toricMonoid 𝕜 p τ`.

## Main results

* `image_subset_toricMonoid_of_mapsTo`: if `φ.baseChange 𝕜` maps `σ` into `σ'`, `ψ` is adjoint
  to `φ` for the pairings and `A' ⊆ P_{σ'}`, then `ψ '' A' ⊆ P_σ`.

## Implementation notes

Since the pairings `p`, `p'` are arbitrary, the dual map is supplied as `ψ : M' →ₗ[R] M`
together with the adjointness `p (ψ m') u = p' m' (φ u)`; for lattices with the evaluation
pairings it is `φ.dualMap`, and the adjointness holds by `rfl`. The real extension `φ_ℝ` is
`φ.baseChange 𝕜`. Neither `σ` nor `σ'` needs to be a cone.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

variable {R M N M' N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N']

/-- Pull-back of lattice points along a lattice map: if `φ : N →ₗ[R] N'` has `𝕜`-linear
extension mapping `σ` into `σ'`, and `ψ : M' →ₗ[R] M` is its dual map for the pairings `p`, `p'`
(`p (ψ m') u = p' m' (φ u)`), then `ψ` maps every subset `A'` of `P_{σ'}` into `P_σ`. -/
@[mmp "lem_tsr_linearity_pullback_monoid"]
public theorem image_subset_toricMonoid_of_mapsTo {𝕜 : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [Algebra R 𝕜] {p : M →ₗ[R] N →ₗ[R] R} {p' : M' →ₗ[R] N' →ₗ[R] R}
    {φ : N →ₗ[R] N'} {ψ : M' →ₗ[R] M} (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u))
    {σ : Set (𝕜 ⊗[R] N)} {σ' : Set (𝕜 ⊗[R] N')} (hσ : Set.MapsTo (φ.baseChange 𝕜) σ σ')
    {A' : Set M'} (hA' : A' ⊆ toricMonoid 𝕜 p' σ') :
    ψ '' A' ⊆ toricMonoid 𝕜 p σ := by
  have h : ∀ (m' : M') (u : 𝕜 ⊗[R] N), pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ ψ m') =
      pairingBaseChange 𝕜 p'.flip (φ.baseChange 𝕜 u) (1 ⊗ₜ m') := by
    intro m' u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp [hφψ]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rintro _ ⟨m', hm', rfl⟩ u hu
  change 0 ≤ pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ ψ m')
  rw [h]
  exact hA' hm' (hσ hu)

end MMP

end
