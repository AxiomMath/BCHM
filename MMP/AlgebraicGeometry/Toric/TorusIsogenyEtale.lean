module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
import MMP.RingTheory.Etale.AddMonoidAlgebra

/-!
# Isogenies of tori are finite étale

Let `k` be a commutative ring and let `ψ : N₂ → N''` be an injective homomorphism of lattices
of the same rank, so that its image has finite index `d = [N'' : ψ(N₂)]`. Let `M₂` and `M''` be
the dual lattices, with dual map `ψ^* : M'' → M₂`, and write `T_N` for the torus of a lattice
`N`, the affine toric variety of the zero cone, and `χ^m` for the character of `m` in the group
algebra `k[M]`. The toric morphism `T_ψ : T_{N₂} ⟶ T_{N''}` is `Spec` of the ring homomorphism
`k[M''] → k[M₂]`, `χ^{m} ↦ χ^{ψ^* m}`. The dual map `ψ^*` is injective, `d` times every element
of `M₂` lies in its image, and `M₂ / ψ^*M''` is finite. Hence `k[M₂]` is a free `k[M'']`-module
of finite rank, with basis the characters of a set of coset representatives, and it is formally
unramified: for `m ∈ M₂` the character `χ^m` satisfies `(χ^m)^d = χ^{d m} ∈ k[M'']`, so
`d (χ^m)^{d-1} dχ^m = 0` and `dχ^m = 0` when `d` is invertible in `k`. A finite free formally
unramified algebra is finite étale.

## Main results

* `isFinite_and_etale_toricMorphism_zero_of_injective`: for an injective `ψ` whose image has
  index invertible in `k`, the toric morphism of `ψ` on the zero cones is finite and étale.

## Implementation notes

* [CLS11] works over `ℂ`. Here the coefficient ring `k` is any commutative ring, and what is used
  of it is that the index `[N'' : ψ(N₂)]` is invertible in `k`, which holds over any field of
  characteristic zero.
* For an injective `ψ` the condition "`N₂` and `N''` have the same rank" is equivalent to
  "`ψ(N₂)` has finite index in `N''`". The hypothesis that the index is a unit of `k` implies
  that it is nonzero as soon as `k` is nontrivial, so it subsumes the rank condition; over the
  zero ring both schemes are empty.
* The torus `T_N` is the affine toric variety `affineToricVariety k ℝ p {0}` of the zero cone
  `{0} ⊆ ℝ ⊗[ℤ] N`, for the evaluation pairing `p = LinearMap.id` on `Module.Dual ℤ N`; the dual
  map of `ψ` is `ψ.dualMap`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open TensorProduct AlgebraicGeometry

universe u

namespace MMP

section ZeroCone

/-- The monoid of lattice points of the dual of the zero cone is everything. -/
private theorem toricMonoid_zero_cone {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) :
    toricMonoid ℝ p ({0} : Set (ℝ ⊗[ℤ] N)) = ⊤ := by
  refine top_unique fun m _ => ?_
  intro u hu
  have : u = 0 := by simpa using hu
  subst this
  simp

/-- The coordinate ring of the zero-cone affine toric variety is the whole group algebra. -/
private theorem val_bijective_zero_cone (k : Type*) [CommRing k] {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) :
    Function.Bijective
      (supportedSubalgebra k (toricMonoid ℝ p ({0} : Set (ℝ ⊗[ℤ] N)))).val := by
  have h : supportedSubalgebra k (toricMonoid ℝ p ({0} : Set (ℝ ⊗[ℤ] N))) = ⊤ := by
    classical
    rw [toricMonoid_zero_cone]
    ext x
    simp [AddMonoidAlgebra.mem_supported]
  refine ⟨Subtype.val_injective, fun x => ⟨⟨x, by rw [h]; trivial⟩, rfl⟩⟩

end ZeroCone

/-- **Isogenies of tori are finite étale.** Let `ψ : N₂ →ₗ[ℤ] N''` be an injective homomorphism
of lattices whose image has index invertible in `k` (for instance, `N₂` and `N''` of the same
rank and `k` a field of characteristic zero). Then the toric morphism `T_ψ : T_{N₂} ⟶ T_{N''}`
of `ψ` on the zero cones is finite and étale. -/
@[mmp "lem_tsr_ak_isogeny_etale"]
public theorem isFinite_and_etale_toricMorphism_zero_of_injective (k : Type*) [CommRing k]
    {N₂ N'' : Type u} [AddCommGroup N₂] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    [AddCommGroup N''] [Module.Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ)
    (hk : IsUnit ((LinearMap.range ψ).toAddSubgroup.index : k)) :
    IsFinite (toricMorphism k ℝ
        (p := (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂))
        (p' := (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N''))
        ψ ψ.dualMap (fun _ _ => rfl) (σ := {0}) (σ' := {0})
        (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (map_zero _)))) ∧
      Etale (toricMorphism k ℝ
        (p := (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂))
        (p' := (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N''))
        ψ ψ.dualMap (fun _ _ => rfl) (σ := {0}) (σ' := {0})
        (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (map_zero _)))) := by
  classical
  set d := (LinearMap.range ψ).toAddSubgroup.index
  set j : Module.Dual ℤ N'' →+ Module.Dual ℤ N₂ := ψ.dualMap.toAddMonoidHom
  have hmain : (AddMonoidAlgebra.mapDomainAlgHom k k j :
        AddMonoidAlgebra k (Module.Dual ℤ N'') →ₐ[k]
          AddMonoidAlgebra k (Module.Dual ℤ N₂)).toRingHom.Finite ∧
      (AddMonoidAlgebra.mapDomainAlgHom k k j :
        AddMonoidAlgebra k (Module.Dual ℤ N'') →ₐ[k]
          AddMonoidAlgebra k (Module.Dual ℤ N₂)).toRingHom.Etale := by
    refine AddMonoidAlgebra.finite_and_etale_mapDomain j d hk
      (ψ.index_nsmul_mem_range_dualMap hψ) ?_
    by_cases hd0 : d = 0
    · rw [hd0, Nat.cast_zero, isUnit_zero_iff] at hk
      exact Or.inr (subsingleton_of_zero_eq_one hk)
    · exact Or.inl ⟨ψ.injective_dualMap_of_index_ne_zero hψ hd0,
        ψ.finite_quotient_range_dualMap hψ hd0⟩
  let eR := RingEquiv.ofBijective
    (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N'')
      ({0} : Set (ℝ ⊗[ℤ] N'')))).val.toRingHom (val_bijective_zero_cone k _)
  let eS := RingEquiv.ofBijective
    (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂)
      ({0} : Set (ℝ ⊗[ℤ] N₂)))).val.toRingHom (val_bijective_zero_cone k _)
  refine ⟨?_, ?_⟩
  · unfold toricMorphism
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom]
    exact RingHom.finite_respectsIso.of_ringEquiv_comm eR eS _ _ (fun x => rfl) hmain.1
  · unfold toricMorphism
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
    exact RingHom.Etale.respectsIso.of_ringEquiv_comm eR eS _ _ (fun x => rfl) hmain.2

end MMP
