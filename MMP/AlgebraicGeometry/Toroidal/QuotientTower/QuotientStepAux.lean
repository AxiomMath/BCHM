module

public import Mathlib
public import MMP.Attr

/-!
Monoid schemes and the product and unit algebras, used to describe the good quotient of a cobordant
blow-up as a relative `Proj` (`QuotientStep.lean`).
-/

@[expose] public section

namespace MMP.CobordantQuotientStep

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
open scoped TensorProduct MonObj

  Opposite Limits



section Torus


variable {R : CommRingCat.{u}}




noncomputable def prodAlg (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (AddMonoidAlgebra R A) ⊗[R] (AddMonoidAlgebra R B) ≃ₐ[R] AddMonoidAlgebra R (A × B) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.inl A B))
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.inr A B))
      (fun _ _ => Commute.all _ _))
    (AddMonoidAlgebra.lift R ((AddMonoidAlgebra R A) ⊗[R] (AddMonoidAlgebra R B)) (A × B)
      { toFun := fun p => AddMonoidAlgebra.single p.toAdd.1 (1 : R) ⊗ₜ[R]
          AddMonoidAlgebra.single p.toAdd.2 (1 : R)
        map_one' := by
          simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero]
          rfl
        map_mul' := fun p q => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Algebra.TensorProduct.tmul_mul_tmul]
          simp [AddMonoidAlgebra.single_mul_single] })
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro p
        simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
      · exact Subsingleton.elim _ _)
    (by
      apply Algebra.TensorProduct.ext
      · apply AddMonoidAlgebra.algHom_ext
        · intro a
          simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
          rfl
        · exact Subsingleton.elim _ _
      · apply AddMonoidAlgebra.algHom_ext
        · intro a
          simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
          rfl
        · exact Subsingleton.elim _ _)





noncomputable def unitAlg : AddMonoidAlgebra R PUnit.{u + 1} ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (Bialgebra.counitAlgHom R (AddMonoidAlgebra R PUnit.{u + 1}))
    AddMonoidAlgebra.singleZeroAlgHom (Subsingleton.elim _ _)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        obtain rfl : m = 0 := Subsingleton.elim _ _
        simp
      · exact Subsingleton.elim _ _)






/-- The monoid scheme `Spec R[ℤ]` is `Spec R[ULift ℤ]`. -/
noncomputable def monUliftIso :
    Mon.mk ((Spec (.of (AddMonoidAlgebra R ℤ))).asOver (Spec R)) ≅
      Mon.mk ((Spec (.of (AddMonoidAlgebra R (ULift.{u} ℤ)))).asOver (Spec R)) :=
  (bialgSpec R).mapIso
    (CommBialgCat.isoMk (AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ))).op

end Torus


end MMP.CobordantQuotientStep
