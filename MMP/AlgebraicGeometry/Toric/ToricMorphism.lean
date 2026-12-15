module
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Toric morphisms of affine toric varieties

Let $σ ⊆ N_ℝ$ and $σ' ⊆ N'_ℝ$ be cones and let $φ : N → N'$ be a homomorphism of lattices whose
real extension $φ_ℝ$ maps $σ$ into $σ'$. The dual map $φ^* : M' → M$, $m' ↦ m' ∘ φ$, satisfies
$⟨φ^* m', u⟩ = ⟨m', φ_ℝ u⟩$, which is nonnegative for $u ∈ σ$ and $m' ∈ P_{σ'}$; hence $φ^*$ maps
$P_{σ'}$ into $P_σ$, and the $ℂ$-linear map $ℂ[P_{σ'}] → ℂ[P_σ]$, $χ^{m'} ↦ χ^{φ^* m'}$, is a ring
homomorphism. The *toric morphism* $X_φ : X_σ → X_{σ'}$ is the induced morphism of spectra.

## Main definitions

* `toricMorphism`: for pairings `p : M →ₗ[R] N →ₗ[R] R` and `p' : M' →ₗ[R] N' →ₗ[R] R`, linear
  maps `φ : N →ₗ[R] N'` and `ψ : M' →ₗ[R] M` adjoint for the pairings, and subsets
  `σ : Set (A ⊗[R] N)`, `σ' : Set (A ⊗[R] N')` with `φ.baseChange A` mapping `σ` into `σ'`, the
  morphism `affineToricVariety k A p σ ⟶ affineToricVariety k A p' σ'` of spectra induced by the
  restriction of `AddMonoidAlgebra.mapDomainAlgHom k k ψ.toAddMonoidHom` to the subalgebras
  `supportedSubalgebra k (toricMonoid A p' σ')` and `supportedSubalgebra k (toricMonoid A p σ)`.

## Implementation notes

The pairings are arbitrary, so the dual map $φ^*$ is not determined by $φ$; it is supplied as
`ψ : M' →ₗ[R] M` together with the adjointness `p (ψ m') u = p' m' (φ u)`. For lattices with
`M = Module.Dual ℤ N`, `M' = Module.Dual ℤ N'` and the evaluation pairings `LinearMap.id`, the
dual map is `ψ = φ.dualMap` and the adjointness holds by `rfl`. The real extension $φ_ℝ$ is
`φ.baseChange A`. Neither `σ` nor `σ'` needs to be a cone. The character lattices `M` and `M'`
lie in a common universe, so that both spectra are schemes in the same universe.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

universe u

variable {R N N' : Type*} {M M' : Type u} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N']

/-- The toric morphism $X_φ : X_σ ⟶ X_{σ'}$ of affine toric varieties. Here `φ : N →ₗ[R] N'`
has `A`-linear extension `φ.baseChange A` mapping `σ` into `σ'`, and `ψ : M' →ₗ[R] M` is the dual
map of `φ` for the pairings `p`, `p'` (`p (ψ m') u = p' m' (φ u)`). The morphism is `Spec` of the
ring homomorphism $k[P_{σ'}] → k[P_σ]$, $χ^{m'} ↦ χ^{ψ m'}$. -/
@[mmp "def_tsr_toric_morphism"]
public noncomputable def toricMorphism (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    affineToricVariety k A p σ ⟶ affineToricVariety k A p' σ' :=
  Spec.map <| CommRingCat.ofHom <| AlgHom.toRingHom <|
    ((AddMonoidAlgebra.mapDomainAlgHom k k ψ.toAddMonoidHom).comp
      (supportedSubalgebra k (toricMonoid A p' σ')).val).codRestrict
      (supportedSubalgebra k (toricMonoid A p σ)) (by
        classical
        have h : ∀ (m' : M') (u : A ⊗[R] N), pairingBaseChange A p.flip u (1 ⊗ₜ ψ m') =
            pairingBaseChange A p'.flip (φ.baseChange A u) (1 ⊗ₜ m') := by
          intro m' u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul a n => simp [hφψ]
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        have key : ∀ m' ∈ toricMonoid A p' σ', ψ m' ∈ toricMonoid A p σ := by
          intro m' hm' u hu
          change 0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ ψ m')
          rw [h]
          exact hm' (hσ hu)
        intro x
        obtain ⟨x, hx⟩ := x
        simp only [AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
          Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported] at hx ⊢
        rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain]
        intro m hm
        obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
        exact key m' (hx hm'))

end MMP

end
