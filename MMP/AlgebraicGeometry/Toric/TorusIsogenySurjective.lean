module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism

/-!
# Isogenies of tori are surjective

Let `k` be a commutative ring and let `ψ : N₂ →ₗ[ℤ] N''` be an injective homomorphism between
lattices (finitely generated free `ℤ`-modules) of the same rank, with dual lattices
`M₂ = Module.Dual ℤ N₂` and `M'' = Module.Dual ℤ N''` and dual map `ψ^* = ψ.dualMap : M'' → M₂`.
For a lattice `N` with dual `M`, write `k[M]` for the group algebra of `M` over `k`, with basis
the characters `χ^m` for `m ∈ M`, and `T_N` for the torus over `k`: the affine toric variety of
the zero cone, whose coordinate ring is `k[M]`. The toric morphism `T_ψ : T_{N₂} ⟶ T_{N''}` is
`Spec` of the ring homomorphism `k[M''] → k[M₂]` sending `χ^{m''}` to `χ^{ψ^* m''}`. Then `T_ψ`
is surjective.

## Main results

* `surjective_toricMorphism_of_injective`: for an injective `ψ : N₂ →ₗ[ℤ] N''` between lattices
  of the same rank, the toric morphism of `ψ` between the tori of the zero cones is surjective.

## Implementation notes

The torus `T_N` is the affine toric variety `affineToricVariety k ℝ LinearMap.id {0}` of the zero
cone `{0} ⊆ ℝ ⊗[ℤ] N`, with the evaluation pairing on `Module.Dual ℤ N`; its coordinate ring is
the subalgebra `⊤` of `k[M]`. The dual map `ψ^*` is `ψ.dualMap`. The coefficient ring `k` is an
arbitrary commutative ring rather than `ℂ`: both tori are empty when `k` is the zero ring.

Since `ψ` is injective between lattices of the same rank, there is `φ : N'' → N₂` and `n ≠ 0`
with `ψ ∘ φ = n • id` and `φ ∘ ψ = n • id`. Dually `ψ^*` is injective and `n • M₂ ⊆ ψ^* M''`,
so that `k[M''] → k[M₂]` is injective and integral, hence surjective on spectra by lying over.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00], §§3–5
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace MMP

private lemma spec_map_surjective_of_isIntegral {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hi : Function.Injective f) (hint : f.IsIntegral) :
    Surjective (Spec.map (CommRingCat.ofHom f)) := by
  rw [surjective_iff]
  exact hint.comap_surjective hi

private lemma injective_and_isIntegral_codRestrict (k : Type*) [CommRing k] {M₁ M₂ : Type u}
    [AddCommGroup M₁] [AddCommGroup M₂] (g : M₁ →+ M₂) (h : M₂ →+ M₁) (n : ℕ) (hn : n ≠ 0)
    (h1 : ∀ m, g (h m) = n • m) (hg : Function.Injective g)
    (S₁ : Subalgebra k (AddMonoidAlgebra k M₁)) (S₂ : Subalgebra k (AddMonoidAlgebra k M₂))
    (hS₁ : ∀ x, x ∈ S₁) (hS₂ : ∀ x, x ∈ S₂)
    (hmem : ∀ x, ((AddMonoidAlgebra.mapDomainAlgHom k k g).comp S₁.val) x ∈ S₂) :
    Function.Injective
      (((AddMonoidAlgebra.mapDomainAlgHom k k g).comp S₁.val).codRestrict S₂ hmem).toRingHom ∧
    (((AddMonoidAlgebra.mapDomainAlgHom k k g).comp S₁.val).codRestrict S₂ hmem).toRingHom.IsIntegral
    := by
  classical
  set F := ((AddMonoidAlgebra.mapDomainAlgHom k k g).comp S₁.val).codRestrict S₂ hmem with hF
  have hFv : ∀ x : S₁, ((F x : S₂) : AddMonoidAlgebra k M₂) =
      AddMonoidAlgebra.mapDomain g (x : AddMonoidAlgebra k M₁) := fun x => rfl
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact AddMonoidAlgebra.mapDomain_injective hg this
  · letI : Algebra S₁ S₂ := F.toRingHom.toAlgebra
    have hu : ∀ m : M₂, IsIntegral S₁ (⟨AddMonoidAlgebra.single m 1, hS₂ _⟩ : S₂) := by
      intro m
      refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
      have : (⟨AddMonoidAlgebra.single m (1 : k), hS₂ _⟩ : S₂) ^ n =
          algebraMap S₁ S₂ ⟨AddMonoidAlgebra.single (h m) 1, hS₁ _⟩ := by
        apply Subtype.ext
        have e : ((algebraMap S₁ S₂ ⟨AddMonoidAlgebra.single (h m) (1 : k), hS₁ _⟩ : S₂) :
            AddMonoidAlgebra k M₂) = AddMonoidAlgebra.mapDomain g
              (AddMonoidAlgebra.single (h m) 1) := rfl
        rw [e, AddMonoidAlgebra.mapDomain_single, h1, Subalgebra.coe_pow]
        simp [AddMonoidAlgebra.single_pow]
      rw [this]
      exact isIntegral_algebraMap
    intro b
    obtain ⟨x, -⟩ := b
    have key : ∀ x : AddMonoidAlgebra k M₂, IsIntegral S₁ (⟨x, hS₂ x⟩ : S₂) := by
      intro x
      induction x using AddMonoidAlgebra.induction_on with
      | of m =>
        convert hu m using 2
        simp [AddMonoidAlgebra.of_apply]
      | add x y hx hy =>
        have e : (⟨x + y, hS₂ _⟩ : S₂) = ⟨x, hS₂ x⟩ + ⟨y, hS₂ y⟩ := rfl
        rw [e]
        exact hx.add hy
      | smul r x hx =>
        have e : (⟨r • x, hS₂ _⟩ : S₂) = algebraMap k S₂ r * ⟨x, hS₂ x⟩ := by
          apply Subtype.ext
          simp [Algebra.smul_def]
        rw [e]
        have e2 : algebraMap k S₂ r = algebraMap S₁ S₂ (algebraMap k S₁ r) := (F.commutes r).symm
        rw [e2]
        exact isIntegral_algebraMap.mul hx
    exact key x

private lemma exists_nsmul_eq_of_injective {N₂ N'' : Type*} [AddCommGroup N₂] [Module.Free ℤ N₂]
    [Module.Finite ℤ N₂] [AddCommGroup N''] [Module.Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ)
    (hrank : Module.finrank ℤ N₂ = Module.finrank ℤ N'') :
    ∃ (n : ℕ) (φ : N'' →ₗ[ℤ] N₂), n ≠ 0 ∧ ∀ y, ψ (φ y) = n • y := by
  have hfin : Finite (N'' ⧸ LinearMap.range ψ) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (by rw [LinearMap.finrank_range_of_inj hψ, hrank])
  have hmem : ∀ y : N'', Nat.card (N'' ⧸ LinearMap.range ψ) • y ∈ LinearMap.range ψ := by
    intro y
    have := Fintype.ofFinite (N'' ⧸ LinearMap.range ψ)
    have := card_nsmul_eq_zero (G := N'' ⧸ LinearMap.range ψ) (x := Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      ← Nat.card_eq_fintype_card] at this
    exact this
  let g : N'' →ₗ[ℤ] LinearMap.range ψ :=
    LinearMap.codRestrict _
      (Nat.card (N'' ⧸ LinearMap.range ψ) • (LinearMap.id : N'' →ₗ[ℤ] N'')) (by simpa using hmem)
  refine ⟨Nat.card (N'' ⧸ LinearMap.range ψ),
    (LinearEquiv.ofInjective ψ hψ).symm.toLinearMap ∘ₗ g, Nat.card_pos.ne', fun y => ?_⟩
  have := (LinearEquiv.ofInjective ψ hψ).apply_symm_apply (g y)
  simpa [g] using this

/-- **Isogenies of tori are surjective.** Let `ψ : N₂ →ₗ[ℤ] N''` be an injective homomorphism of
lattices of the same rank. Then the toric morphism `T_ψ : T_{N₂} ⟶ T_{N''}` of `ψ` between the
affine toric varieties of the zero cones is surjective. -/
@[mmp "lem_tsr_ak_isogeny_surjective"]
public theorem surjective_toricMorphism_of_injective (k : Type*) [CommRing k]
    {N₂ N'' : Type u} [AddCommGroup N₂] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    [AddCommGroup N''] [Module.Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ)
    (hrank : Module.finrank ℤ N₂ = Module.finrank ℤ N'') :
    Surjective (toricMorphism k ℝ
      (p := (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂))
      (p' := (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N''))
      ψ ψ.dualMap (fun _ _ => rfl) (σ := {0}) (σ' := {0})
      (fun _ hx => by simp_all)) := by
  obtain ⟨n, φ, hn, hφ⟩ := exists_nsmul_eq_of_injective ψ hψ hrank
  have hφψ : ∀ x, φ (ψ x) = n • x := fun x => hψ (by rw [hφ, map_nsmul])
  unfold toricMorphism
  have h1 : ∀ m : Module.Dual ℤ N₂, ψ.dualMap.toAddMonoidHom (φ.dualMap.toAddMonoidHom m) =
      n • m := by
    intro m
    ext x
    simp [hφψ]
  have h2 : ∀ m : Module.Dual ℤ N'', φ.dualMap.toAddMonoidHom (ψ.dualMap.toAddMonoidHom m) =
      n • m := by
    intro m
    ext x
    simp [hφ]
  have hg : Function.Injective ψ.dualMap.toAddMonoidHom := by
    intro a b hab
    have := congrArg φ.dualMap.toAddMonoidHom hab
    rw [h2, h2] at this
    exact smul_right_injective _ hn this
  have hP : ∀ {N : Type u} [AddCommGroup N] (x : AddMonoidAlgebra k (Module.Dual ℤ N)),
      x ∈ supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) {0}) := by
    intro N _ x
    simp only [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    intro m _
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp
  apply spec_map_surjective_of_isIntegral
  · refine (injective_and_isIntegral_codRestrict k ψ.dualMap.toAddMonoidHom
      φ.dualMap.toAddMonoidHom n hn h1 hg _ _ (fun x => hP _) (fun x => hP _) _).1
  · refine (injective_and_isIntegral_codRestrict k ψ.dualMap.toAddMonoidHom
      φ.dualMap.toAddMonoidHom n hn h1 hg _ _ (fun x => hP _) (fun x => hP _) _).2

end MMP

end
