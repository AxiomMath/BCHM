module
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.BoundaryZeroLocus

/-!
# The boundary of a weakly semistable cone is vertical

Let `N` be a lattice with dual lattice `M`, and write `N_ℝ = N ⊗ ℝ` and `M_ℝ = M ⊗ ℝ`. Let
`σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone with dual cone `σ^∨ ⊆ M_ℝ` and affine toric
variety `X_σ = Spec ℂ[σ^∨ ∩ M]`. Let `n` be a natural number and `φ : N → ℤ^n` a homomorphism for
which `(σ, φ)` is a weakly semistable cone, in the sense of `PointedCone.IsWeaklySemistable`. Write
`e₁^*, …, e_n^*` for the dual basis of `(ℤ^n)^*`, `χ^m` for the character of a lattice point `m`
and `φ^*` for the dual map of `φ`. Affine space `𝔸^n` is the affine toric variety of the orthant
`ℝ^n_{≥0}`, with coordinates `t_j = χ^{e_j^*}` and boundary `∂𝔸^n = V(t₁ ⋯ t_n)`. The toric
morphism `X_φ : X_σ → 𝔸^n` pulls `t_j` back to `χ^{φ^* e_j^*}`, so `X_φ` pulls `t₁ ⋯ t_n` back to
the boundary monomial `χ^{φ^*(e₁^* + ⋯ + e_n^*)}`. The toric boundary `∂X_σ` is the zero locus of
the boundary monomial, so the toric boundary is vertical: `∂X_σ = X_φ⁻¹(∂𝔸^n)` is the preimage of
the boundary of `𝔸^n`.

## Main results

* `PointedCone.IsWeaklySemistable.preimage_toricMorphism_zeroLocus`: for a weakly semistable cone
  `(σ, φ)`, the preimage `X_φ⁻¹(∂𝔸^n)` of the boundary of affine space is the toric boundary
  `∂X_σ`.

## Implementation notes

The field `ℂ` is replaced by an arbitrary commutative ring `k`, and `ℝ` by an arbitrary linearly
ordered field `𝕜`. The coordinate set `{1, …, n}` is replaced by a finite type `ι`: `ℤ^n`,
`ℝ^n_{≥0}` and `𝔸^n` become `ι → ℤ`, the orthant `𝕜^ι_{≥0}` of `𝕜 ⊗[ℤ] (ι → ℤ)` and `𝔸^ι`. The
lattice `N` is finite and free, paired perfectly with `M` by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. The dual
lattice of `ι → ℤ` is `Module.Dual ℤ (ι → ℤ)`, with the evaluation pairing `LinearMap.id`, and
`e_j^* = LinearMap.proj j`.

The affine space `𝔸^ι` is the affine toric variety `X_{𝕜^ι_{≥0}} = Spec k[P]` of the orthant
`𝕜^ι_{≥0} = {u | ∀ j, 0 ≤ ⟨u, e_j^*⟩}`, where `P = (𝕜^ι_{≥0})^∨ ∩ Module.Dual ℤ (ι → ℤ)` is the
monoid `toricMonoid` of lattice points nonnegative on the orthant. The coordinates of `𝔸^ι` are the
characters `t_j = χ^{e_j^*} ∈ k[P]`, and `∂𝔸^ι` is the zero locus `V(∏ j, t_j)` of the product of
the coordinates. The dual map `φ^* : Module.Dual ℤ (ι → ℤ) → M` is supplied as `ψ` together with
the adjointness `p (ψ m') u = m' (φ u)`; for `M = Module.Dual ℤ N` and `p = LinearMap.id`, the map
`φ.dualMap` satisfies the adjointness. The inclusion `φ_𝕜(σ) ⊆ 𝕜^ι_{≥0}` for the base change
`φ_𝕜 = φ.baseChange 𝕜`, needed to form the toric morphism `toricMorphism k 𝕜 φ ψ`, is a hypothesis.
The character lattices `M` and `Module.Dual ℤ (ι → ℤ)` lie in a common universe `u`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u

/-- **The boundary of a weakly semistable cone is vertical.** Let `(σ, φ)` be a weakly semistable
cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral, mapped by `φ.baseChange 𝕜` into the
orthant `𝕜^ι_{≥0}`, and let `X_φ : X_σ ⟶ 𝔸^ι = X_{𝕜^ι_{≥0}}` be the toric morphism, with `ψ` the
dual map of `φ`. Then the preimage under `X_φ` of the boundary `∂𝔸^ι = V(∏ j, t_j)`, where
`t_j = χ^{e_j^*}` is the character of `e_j^* = LinearMap.proj j`, is the toric boundary `∂X_σ`. -/
@[mmp "lem_tsr_ws_boundary_vertical"]
public theorem PointedCone.IsWeaklySemistable.preimage_toricMorphism_zeroLocus
    {k : Type*} [CommRing k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} {ι : Type u} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = m' (φ u))
    (hφσ : Set.MapsTo (φ.baseChange 𝕜) (σ : Set (𝕜 ⊗[ℤ] N))
      {u | ∀ j : ι, 0 ≤ pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    (toricMorphism k 𝕜 (p := p) (p' := LinearMap.id) φ ψ hφψ hφσ).base ⁻¹'
        PrimeSpectrum.zeroLocus
          {∏ j : ι, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid 𝕜
              (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ))
              {u | ∀ j : ι, 0 ≤ pairingBaseChange 𝕜
                (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} =
      ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p σ)) := by
  classical
  have hψ : p (ψ (∑ j : ι, LinearMap.proj j)) = boundaryMonomialExponent φ := by
    ext v
    simp [hφψ]
  obtain ⟨hχ, hbd⟩ := hws.support_toricBoundary_eq_zeroLocus (k := k) hσ hσs hψ
  rw [hbd]
  refine (PrimeSpectrum.preimage_comap_zeroLocus _ _).trans ?_
  rw [Set.image_singleton]
  congr 2
  apply Subtype.ext
  simp only [toricMorphism, map_prod]
  rw [SubmonoidClass.coe_finset_prod]
  simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.coe_codRestrict, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
    AddMonoidAlgebra.mapDomainAlgHom_apply, Finsupp.mapDomain_single]
  simp only [map_sum, AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
  simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one]

end MMP

end
