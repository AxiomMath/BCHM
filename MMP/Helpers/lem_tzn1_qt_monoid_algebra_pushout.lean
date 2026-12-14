module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_monoid_algebra_pushout`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_monoid_algebra_pushout` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_monoid_algebra_pushout

open TensorProduct



lemma algHom_ext_single' {k M B : Type*} [CommSemiring k] [AddMonoid M] [Semiring B]
    [Algebra k B] {φ ψ : AddMonoidAlgebra k M →ₐ[k] B}
    (h : ∀ m, φ (AddMonoidAlgebra.single m 1) = ψ (AddMonoidAlgebra.single m 1)) : φ = ψ := by
  refine AddMonoidAlgebra.algHom_ext h ?_
  refine AlgHom.ext fun x => ?_
  have e : (AddMonoidAlgebra.single 0 x : AddMonoidAlgebra k M) =
      x • AddMonoidAlgebra.single 0 1 := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [AlgHom.comp_apply, AddMonoidAlgebra.singleZeroAlgHom_apply, e, map_smul, h]



lemma algebraMap_eq_mapDomainAlgHom {k R P : Type*} [CommSemiring k] [AddCommMonoid R]
    [AddCommMonoid P] (a : R →+ P)
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (s : AddMonoidAlgebra k R) :
    algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P) s =
      AddMonoidAlgebra.mapDomainAlgHom k k a s := by
  have : (IsScalarTower.toAlgHom k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)) =
      AddMonoidAlgebra.mapDomainAlgHom k k a := by
    refine algHom_ext_single' fun r => ?_
    simpa [AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.mapDomain_single] using ha r
  exact DFunLike.congr_fun this s

section inv

variable {k R P Q : Type*} [CommSemiring k] [AddCommMonoid R] [AddCommMonoid P] [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q) [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)] [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]

lemma single_add_tmul_eq
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) (r : R) (p : P) (q : Q) :
    (AddMonoidAlgebra.single (a r + p) 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k Q) =
      (AddMonoidAlgebra.single p 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single (c r + q) 1 : AddMonoidAlgebra k Q) := by
  have h1 : (AddMonoidAlgebra.single (a r + p) 1 : AddMonoidAlgebra k P) =
      (AddMonoidAlgebra.single r 1 : AddMonoidAlgebra k R) •
        (AddMonoidAlgebra.single p 1 : AddMonoidAlgebra k P) := by
    rw [Algebra.smul_def, ha, AddMonoidAlgebra.single_mul_single, one_mul]
  have h2 : (AddMonoidAlgebra.single (c r + q) 1 : AddMonoidAlgebra k Q) =
      (AddMonoidAlgebra.single r 1 : AddMonoidAlgebra k R) •
        (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k Q) := by
    rw [Algebra.smul_def, hc, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [h1, h2, TensorProduct.smul_tmul]

/-- The additive map `(p, q) ↦ χ^p ⊗ χ^q` on `P × Q`, with values in the additive version of the
tensor product. -/
noncomputable def tmulAddHom :
    P × Q →+ Additive (AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q) where
  toFun x := Additive.ofMul
    ((AddMonoidAlgebra.single x.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
      (AddMonoidAlgebra.single x.2 1 : AddMonoidAlgebra k Q))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
  map_add' x y := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    change (AddMonoidAlgebra.single (x + y).1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single (x + y).2 1 : AddMonoidAlgebra k Q) =
      ((AddMonoidAlgebra.single x.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single x.2 1 : AddMonoidAlgebra k Q)) *
      ((AddMonoidAlgebra.single y.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single y.2 1 : AddMonoidAlgebra k Q))
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    rfl

variable [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)] [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]











end inv

end Helpers_lem_tzn1_qt_monoid_algebra_pushout
