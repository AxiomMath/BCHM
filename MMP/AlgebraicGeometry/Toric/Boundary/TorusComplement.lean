module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial
public import MMP.AlgebraicGeometry.Toric.TorusOpen

/-!
# The complement of the torus is the toric boundary

Let `N` be a lattice with dual lattice `M`, and let `σ ⊆ N_ℝ` be a strictly convex rational
polyhedral cone with affine toric variety `X_σ = Spec ℂ[P_σ]`. The inclusion `ℂ[P_σ] ⊆ ℂ[M]`
induces a morphism `ι_σ : T_N = Spec ℂ[M] → X_σ`. The complement of its image is the toric
boundary `∂X_σ`, the union of the toric divisors `D_ρ` over the rays `ρ ∈ σ(1)`. Indeed, for
`m₀ ∈ P_σ` pairing to at least `1` with every primitive ray generator, the image of `ι_σ` is the
principal open set `D(χ^{m₀})`, whose complement `V(χ^{m₀})` is `∂X_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support`: for a salient
  rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, the complement of the image of
  `Spec k[M] → Spec k[P_σ]` is the support of `toricBoundary k 𝕜 p σ`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; the lattice is encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`
with `N` finite and free. The variety `X_σ` is `affineToricVariety k 𝕜 p σ`, the torus is
`Spec k[M]`, the map `ι_σ` is `Spec.map` of the inclusion `(supportedSubalgebra k P_σ).val`, and
its image is the set-theoretic range of the underlying continuous map. The underlying set of `∂X_σ`
is the support of the ideal sheaf `toricBoundary k 𝕜 p σ`.

Salience of `σ` is needed: for a line `σ`, the map `ι_σ` is surjective while `σ` itself is a ray
whose orbit ideal vanishes, so `∂X_σ` is all of `X_σ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

/-- **The complement of the torus is the toric boundary.** For a salient rational polyhedral cone
`σ ⊆ 𝕜 ⊗[ℤ] N`, the complement in `X_σ` of the image of `ι_σ : Spec k[M] → X_σ` is the underlying
set of the toric boundary `∂X_σ`. -/
@[mmp "lem_tsr_torus_complement"]
public theorem PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    (Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) :
        Spec (.of (AddMonoidAlgebra k M)) ⟶ affineToricVariety k 𝕜 p σ).base)ᶜ =
      ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p σ)) := by
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  rw [(PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
      (k := k) p hσ hσs hm₀ hray).2,
    PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) p hσ hσs hm₀
      hray]
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact compl_compl _

end MMP

end
