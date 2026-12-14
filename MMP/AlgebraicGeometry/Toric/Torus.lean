module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp

/-!
# The torus `Spec k[M]` and its products

Let `k` be a commutative ring and `M` a commutative monoid. This file collects facts about the
monoid algebra `k[M]` and the scheme `T = Spec k[M]` over `Spec k` which are used to study the
action of the torus on a toric variety and on the blow-up sequences resolving it.

* The tensor product `k[M] ⊗_k k[N]` is the monoid algebra `k[M × N]`, as `k`-algebras; this
  upgrades Mathlib's `k`-linear equivalence `AddMonoidAlgebra.tensorEquiv`.
* `Spec A → Spec R` is surjective as soon as the `R`-algebra `A` has an `R`-algebra map to `R`;
  for `A = k[M]` the counit `χ^m ↦ 1` is such a map, so `Spec k[M] → Spec k` is surjective.
* A finitely generated torsion-free abelian group is free, so the torus `Spec k[M]` of a lattice
  `M` is that of a Laurent polynomial ring.

## Main definitions

* `AddMonoidAlgebra.tensorAlgEquiv`: the `k`-algebra isomorphism `k[M] ⊗_k k[N] ≃ k[M × N]`.

## Main results

* `AddMonoidAlgebra.tensorAlgEquiv_apply`: it agrees with `AddMonoidAlgebra.tensorEquiv`.
* `AlgebraicGeometry.surjective_Spec_map_algebraMap_of_algHom`: `Spec A → Spec R` is surjective
  when `A` has an `R`-algebra map to `R`.
* `AlgebraicGeometry.surjective_Spec_map_algebraMap_addMonoidAlgebra`: the torus `Spec k[M]` is
  surjective over `Spec k` (an instance).
* `Module.free_int_of_isAddTorsionFree`: a finitely generated torsion-free abelian group is free.
* `AlgEquiv.apply_ofInjective_symm`: the inverse of `AlgEquiv.ofInjective f` is a right inverse
  of `f` on its range.
* `AlgebraicGeometry.eqToHom_blowUp_comp_blowUpToBase`: identifying the blow-ups along equal
  centres commutes with the blow-down maps.
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

/-! ### Tensor products of monoid algebras -/

namespace AddMonoidAlgebra

variable (k : Type*) {M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]

/-- The product of the two `k`-algebra maps `k[M] → k[M × N] ← k[N]` induced by the inclusions
is `AddMonoidAlgebra.tensorEquiv`. -/
private lemma productMap_inl_inr_apply (x : AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N) :
    Algebra.TensorProduct.productMap (mapDomainAlgHom k k (AddMonoidHom.inl M N))
      (mapDomainAlgHom k k (AddMonoidHom.inr M N)) x = tensorEquiv k x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    induction a using induction_linear with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | single n s =>
        rw [tensorEquiv_single_tmul_single]
        simp [mapDomainAlgHom, single_mul_single]

/-- The `k`-algebra isomorphism `k[M] ⊗_k k[N] ≃ k[M × N]`, `χ^m ⊗ χ^n ↦ χ^(m, n)`; its
underlying linear equivalence is `AddMonoidAlgebra.tensorEquiv`. -/
noncomputable def tensorAlgEquiv :
    AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N ≃ₐ[k] AddMonoidAlgebra k (M × N) :=
  AlgEquiv.ofLinearEquiv (tensorEquiv k)
    (by rw [← productMap_inl_inr_apply, map_one])
    (fun x y => by simp only [← productMap_inl_inr_apply, map_mul])

@[simp]
lemma tensorAlgEquiv_apply (x : AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N) :
    tensorAlgEquiv k x = tensorEquiv k x := rfl

@[simp]
lemma toLinearEquiv_tensorAlgEquiv :
    (tensorAlgEquiv k (M := M) (N := N)).toLinearEquiv = tensorEquiv k := rfl

/-- On the algebra side, `AddMonoidAlgebra.tensorAlgEquiv` is the product of the maps induced
by the inclusions `M → M × N ← N`. -/
lemma toAlgHom_tensorAlgEquiv :
    (tensorAlgEquiv k (M := M) (N := N)).toAlgHom =
      Algebra.TensorProduct.productMap (mapDomainAlgHom k k (AddMonoidHom.inl M N))
        (mapDomainAlgHom k k (AddMonoidHom.inr M N)) :=
  AlgHom.ext fun x => (productMap_inl_inr_apply k x).symm

end AddMonoidAlgebra

/-! ### Inverses of injective algebra maps -/

/-- The inverse of `AlgEquiv.ofInjective f hf : A ≃ f.range` is a right inverse of `f` on the
range of `f`. -/
@[simp]
theorem AlgEquiv.apply_ofInjective_symm {k A B : Type*} [CommSemiring k] [Semiring A]
    [Semiring B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Injective f)
    (y : f.range) : f ((AlgEquiv.ofInjective f hf).symm y) = y :=
  congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply y)

/-! ### Finitely generated torsion-free abelian groups -/

/-- A finitely generated torsion-free abelian group is a free `ℤ`-module. -/
theorem Module.free_int_of_isAddTorsionFree {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    [IsAddTorsionFree M] : Module.Free ℤ M :=
  haveI : Module.IsTorsionFree ℤ M := Module.isTorsionFree_int_iff_hasUniqueDiv.2
    ⟨fun _ hn _ _ => IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (.all _ _)⟩
  Module.free_of_finite_type_torsion_free'

namespace AlgebraicGeometry

/-! ### Surjectivity of the torus over the base -/

/-- If the `R`-algebra `A` has an `R`-algebra map `f : A → R`, then `Spec A → Spec R` is
surjective: `Spec f` is a section of it. -/
theorem surjective_Spec_map_algebraMap_of_algHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (f : A →ₐ[R] R) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  haveI : Surjective (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [h]; infer_instance
  exact Surjective.of_comp (Spec.map (CommRingCat.ofHom f.toRingHom)) _

/-- The torus `Spec k[M]` is surjective over `Spec k`, the counit `χ^m ↦ 1` giving a section. -/
instance surjective_Spec_map_algebraMap_addMonoidAlgebra {k M : Type u} [CommRing k]
    [AddCommMonoid M] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) :=
  surjective_Spec_map_algebraMap_of_algHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))

/-! ### Blow-ups along equal centres -/

/-- Identifying the blow-ups of `Y` along equal centres `W₁ = W₂` commutes with the blow-down
maps to `Y`. -/
@[reassoc (attr := simp)]
theorem eqToHom_blowUp_comp_blowUpToBase {Y : Scheme.{u}} {W₁ W₂ : Y.IdealSheafData}
    (e : W₁ = W₂) : eqToHom (congrArg blowUp e.symm) ≫ blowUpToBase W₁ = blowUpToBase W₂ := by
  subst e
  simp

end AlgebraicGeometry
