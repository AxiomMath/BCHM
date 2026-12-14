module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_segre_permutation

/-!
Helpers of card `lem_tzn1_lg_equivariant_embedding`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_lg_equivariant_embedding` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_lg_equivariant_embedding

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection
attribute [local instance] MvPolynomial.gradedAlgebra


attribute [local instance] MvPolynomial.gradedAlgebra



section Aux

variable {R : Type u} [CommRing R]

/-- The linear substitution `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ`, a graded endomorphism of `R[xᵢ]`. -/
noncomputable def lgLinSubst {ι : Type*} [Fintype ι] (A : Matrix ι ι R) :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι R where
  toRingHom := (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R).toRingHom
  map_mem {n x} hx := by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hx).aeval
      (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) (n := 1) (fun i =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          (MvPolynomial.isHomogeneous_X R j).C_mul _)
    rw [one_mul] at h
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 h

theorem lgLinSubst_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (p : MvPolynomial ι R) :
    lgLinSubst A p =
      MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) p :=
  rfl

theorem lgLinSubst_comp {ι : Type*} [Fintype ι] (A B : Matrix ι ι R) :
    (lgLinSubst A).comp (lgLinSubst B) = lgLinSubst (B * A) := by
  refine GradedRingHom.ext fun p => ?_
  rw [GradedRingHom.comp_apply, lgLinSubst_apply, lgLinSubst_apply, lgLinSubst_apply,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem lgLinSubst_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    lgLinSubst (1 : Matrix ι ι R) = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun p => ?_
  change MvPolynomial.aeval _ p = p
  have : (fun i => ∑ j, MvPolynomial.C ((1 : Matrix ι ι R) i j) * MvPolynomial.X j) =
      (MvPolynomial.X : ι → MvPolynomial ι R) := by
    funext i
    simp [Matrix.one_apply]
  rw [this, MvPolynomial.aeval_X_left_apply]

theorem lgIrrelevant_le_linSubst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) [Invertible A] :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
      HomogeneousIdeal.map (lgLinSubst A)
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)) :=
  Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse _ (lgLinSubst (⅟A))
    (by rw [lgLinSubst_comp, invOf_mul_self, lgLinSubst_one])

/-- Every invertible matrix gives a graded substitution `xⱼ ↦ ∑ₗ Aⱼₗ xₗ` inducing a morphism of
projective space. -/
theorem exists_linSubst {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    ∃ (φ : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι R)
      (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
        HomogeneousIdeal.map φ
          (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R))),
      (∀ a : R, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
      ∀ j, φ (MvPolynomial.X j) = ∑ l, MvPolynomial.C (A.1 j l) * MvPolynomial.X l := by
  letI : Invertible A.1 := A.invertible
  refine ⟨lgLinSubst A.1, lgIrrelevant_le_linSubst A.1, fun a => ?_, fun j => ?_⟩
  · rw [lgLinSubst_apply, MvPolynomial.aeval_C]
    rfl
  · rw [lgLinSubst_apply, MvPolynomial.aeval_X]

/-- Renaming the variables along an equivalence induces a morphism of projective spaces. -/
theorem lgIrrelevant_le_rename {σ τ : Type*} (e : σ ≃ τ) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule τ R) ≤
      HomogeneousIdeal.map (renameGradedHom R (⇑e))
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)) :=
  Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse _
    (renameGradedHom R (⇑e.symm))
    (by
      rw [renameGradedHom_comp, show (⇑e ∘ ⇑e.symm) = id from funext fun x => by simp,
        renameGradedHom_id])

/-- A graded `R`-algebra homomorphism that fixes constants induces a morphism of projective spaces
over `Spec R`. -/
theorem lgProjMap_toSpec {k : Type u} [Field k] {σ τ : Type u}
    (φ : MvPolynomial.homogeneousSubmodule σ k →+*ᵍ MvPolynomial.homogeneousSubmodule τ k)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule τ k) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ k)))
    (hC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    Proj.map φ hφ ≫ ProjSpace.toSpec k σ = ProjSpace.toSpec k τ := by
  unfold ProjSpace.toSpec
  rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine RingHom.ext fun a => Subtype.ext ?_
  exact hC a

/-- The permutation matrix with entries `[π i = l]`. -/
def lgPermMat {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] (π : Equiv.Perm ι) :
    Matrix ι ι R :=
  fun i l => if π i = l then 1 else 0

theorem lgPermMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (π₁ π₂ : Equiv.Perm ι) :
    lgPermMat R π₁ * lgPermMat R π₂ = lgPermMat R (π₁.trans π₂) := by
  ext i m
  simp only [Matrix.mul_apply, lgPermMat, ite_mul, one_mul, zero_mul, Equiv.trans_apply]
  rw [Finset.sum_eq_single (π₁ i)]
  · by_cases h : π₂ (π₁ i) = m <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem lgPermMat_one {ι : Type*} [DecidableEq ι] :
    lgPermMat R (1 : Equiv.Perm ι) = 1 := by
  ext i m
  by_cases h : i = m <;> simp [lgPermMat, Matrix.one_apply, h]

theorem lgIsIso_projMap_rename {k : Type u} [Field k] {σ τ : Type u} (e : σ ≃ τ) :
    IsIso (Proj.map (renameGradedHom k (⇑e)) (lgIrrelevant_le_rename (R := k) e)) := by
  refine ⟨⟨Proj.map (renameGradedHom k (⇑e.symm)) (lgIrrelevant_le_rename (R := k) e.symm),
    ?_, ?_⟩⟩
  · rw [← Proj.map_comp]
    refine (projMap_congr _ _ _ _ ?_).trans Proj.map_id
    rw [renameGradedHom_comp, show (⇑e ∘ ⇑e.symm) = id from funext fun x => by simp,
      renameGradedHom_id]
  · rw [← Proj.map_comp]
    refine (projMap_congr _ _ _ _ ?_).trans Proj.map_id
    rw [renameGradedHom_comp, show (⇑e.symm ∘ ⇑e) = id from funext fun x => by simp,
      renameGradedHom_id]

end Aux

section Main

variable {k : Type u} [Field k] {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} {G : Type v} [Group G] [Finite G]


end Main

end Helpers_lem_tzn1_lg_equivariant_embedding
