module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
public import MMP.AlgebraicGeometry.ProjectiveSpace.SegrePermutationAux
public import MMP.AlgebraicGeometry.ProjectiveSpace.PermutationEquivariantEmbedding
public import MMP.AlgebraicGeometry.ProjectiveSpace.ScalarMatrixAction
public import MMP.AlgebraicGeometry.ProjectiveSpace.GraphEmbedding

/-!
# The equivariant graph embedding

Let `g : Z ⟶ B` be a morphism of projective varieties over a field `k` and let a finite group `G`
act on `Z` by automorphisms over `B`. Then there are an integer `N`, a homomorphism
`ρ : G →* PGL_{N+1}(k)` and a closed immersion `i : Z ⟶ ℙ^N_k ×_k B` over `B` which is
`G`-equivariant when `G` acts on `ℙ^N_k ×_k B` through the first factor, by the linear
automorphisms `ρ γ`.

## Main results

* `Mori.exists_pgl_equivariant_closedImmersion`: the equivariant graph embedding.

## Implementation notes

* Włodarczyk works over `ℂ`; here `k` is any field.
* Projective space is `ProjSpace k ι = Proj k[xᵢ : i ∈ ι]` with `ι = ULift (Fin (N + 1))`, and
  `ℙ^N × B` is the fibre product `ℙ^N_k ×_{Spec k} B`.
* An invertible matrix `A` acts on `ℙ^N_k` by `Proj.map φ_A`, where `φ_A` is the `k`-algebra
  endomorphism `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ` of `k[x]`; on points this is `[v] ↦ [A v]`, and it depends only
  on the class of `A` in `PGL_{N+1}(k)`. Rather than introduce this action as a definition, the
  statement characterises `φ_A` by its values on constants and variables, and the automorphism
  `Proj.map φ_A × 𝟙_B` of `ℙ^N_k ×_k B` by its two projections. It asks the equivariance for every
  lift `A` of `ρ γ`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace MMP.Mori

section Aux

variable {R : Type u} [CommRing R]

/-- The linear substitution `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ`, a graded endomorphism of `R[xᵢ]`. -/
private noncomputable def lgLinSubst {ι : Type*} [Fintype ι] (A : Matrix ι ι R) :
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

private theorem lgLinSubst_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (p : MvPolynomial ι R) :
    lgLinSubst A p =
      MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) p :=
  rfl

private theorem lgLinSubst_comp {ι : Type*} [Fintype ι] (A B : Matrix ι ι R) :
    (lgLinSubst A).comp (lgLinSubst B) = lgLinSubst (B * A) := by
  refine GradedRingHom.ext fun p => ?_
  rw [GradedRingHom.comp_apply, lgLinSubst_apply, lgLinSubst_apply, lgLinSubst_apply,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem lgLinSubst_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    lgLinSubst (1 : Matrix ι ι R) = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun p => ?_
  change MvPolynomial.aeval _ p = p
  have : (fun i => ∑ j, MvPolynomial.C ((1 : Matrix ι ι R) i j) * MvPolynomial.X j) =
      (MvPolynomial.X : ι → MvPolynomial ι R) := by
    funext i
    simp [Matrix.one_apply]
  rw [this, MvPolynomial.aeval_X_left_apply]

private theorem lgIrrelevant_le_linSubst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) [Invertible A] :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
      HomogeneousIdeal.map (lgLinSubst A)
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)) :=
  Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse _ (lgLinSubst (⅟A))
    (by rw [lgLinSubst_comp, invOf_mul_self, lgLinSubst_one])

/-- Every invertible matrix gives a graded substitution `xⱼ ↦ ∑ₗ Aⱼₗ xₗ` inducing a morphism of
projective space. -/
private theorem exists_linSubst {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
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
private theorem lgIrrelevant_le_rename {σ τ : Type*} (e : σ ≃ τ) :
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
private theorem lgProjMap_toSpec {k : Type u} [Field k] {σ τ : Type u}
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
private def lgPermMat {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] (π : Equiv.Perm ι) :
    Matrix ι ι R :=
  fun i l => if π i = l then 1 else 0

private theorem lgPermMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (π₁ π₂ : Equiv.Perm ι) :
    lgPermMat R π₁ * lgPermMat R π₂ = lgPermMat R (π₁.trans π₂) := by
  ext i m
  simp only [Matrix.mul_apply, lgPermMat, ite_mul, one_mul, zero_mul, Equiv.trans_apply]
  rw [Finset.sum_eq_single (π₁ i)]
  · by_cases h : π₂ (π₁ i) = m <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem lgPermMat_one {ι : Type*} [DecidableEq ι] :
    lgPermMat R (1 : Equiv.Perm ι) = 1 := by
  ext i m
  by_cases h : i = m <;> simp [lgPermMat, Matrix.one_apply, h]

private theorem lgIsIso_projMap_rename {k : Type u} [Field k] {σ τ : Type u} (e : σ ≃ τ) :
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

variable {k : Type u} [Field k] {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)}
  {G : Type v} [Group G] [Finite G]

private theorem lg_main (hZ : IsProjectiveMorphism sZ) (ρ' : G →* Aut (Over.mk sZ)) :
    ∃ (N : ℕ) (ρ : G →* Matrix.ProjGenLinGroup (ULift.{u} (Fin (N + 1))) k)
      (j : Z ⟶ ProjSpace k (ULift.{u} (Fin (N + 1)))),
      IsClosedImmersion j ∧ j ≫ ProjSpace.toSpec k (ULift.{u} (Fin (N + 1))) = sZ ∧
      ∀ (γ : G) (A : GL (ULift.{u} (Fin (N + 1))) k), Matrix.ProjGenLinGroup.mk A = ρ γ →
        ∀ (φ : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k →+*ᵍ
              MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k)
          (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule _ k) ≤
              HomogeneousIdeal.map φ
                (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule _ k))),
          (∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) →
          (∀ j, φ (MvPolynomial.X j) =
              ∑ l, MvPolynomial.C (A.1 j l) * MvPolynomial.X l) →
          (ρ' γ).asIso.hom.left ≫ j = j ≫ Proj.map φ hφ := by
  classical
  obtain ⟨Λ, hΛf, hΛa, j, hjc, hjS, hj⟩ :=
    exists_isClosedImmersion_projSpace_comp_eq_comp_proj_map hZ ρ'
  by_cases hne : Nonempty Λ
  · obtain ⟨N, hN⟩ : ∃ N, Nat.card Λ = N + 1 :=
      ⟨Nat.card Λ - 1, by have := Nat.card_pos (α := Λ); omega⟩
    haveI := Fintype.ofFinite Λ
    obtain ⟨e⟩ : Nonempty (Λ ≃ ULift.{u} (Fin (N + 1))) :=
      ⟨Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hN]; simp)⟩
    let sg : G → Equiv.Perm (ULift.{u} (Fin (N + 1))) := fun g =>
      e.symm.trans ((MulAction.toPerm (MulOpposite.op g : Gᵐᵒᵖ)).trans e)
    have hsg_mul : ∀ g h, sg (g * h) = (sg g).trans (sg h) := by
      intro g h
      ext i
      simp [sg, mul_smul]
    have hsg_one : sg 1 = 1 := by
      ext i
      simp [sg]
    let Pm : G →* GL (ULift.{u} (Fin (N + 1))) k :=
      { toFun := fun g => ⟨lgPermMat k (sg g), lgPermMat k (sg g⁻¹),
          by rw [lgPermMat_mul, ← hsg_mul, mul_inv_cancel, hsg_one, lgPermMat_one],
          by rw [lgPermMat_mul, ← hsg_mul, inv_mul_cancel, hsg_one, lgPermMat_one]⟩
        map_one' := Units.ext (by
          show lgPermMat k (sg 1) = 1
          rw [hsg_one, lgPermMat_one])
        map_mul' := fun g h => Units.ext (by
          show lgPermMat k (sg (g * h)) = lgPermMat k (sg g) * lgPermMat k (sg h)
          rw [hsg_mul, lgPermMat_mul]) }
    let ρ : G →* Matrix.ProjGenLinGroup (ULift.{u} (Fin (N + 1))) k :=
      Matrix.ProjGenLinGroup.mk.comp Pm
    let T := renameGradedHom k (⇑e.symm)
    have hT := lgIrrelevant_le_rename (R := k) e.symm
    haveI : IsIso (Proj.map T hT) := lgIsIso_projMap_rename e.symm
    refine ⟨N, ρ, j ≫ Proj.map T hT, ?_, ?_, ?_⟩
    · haveI := hjc
      infer_instance
    · rw [Category.assoc, lgProjMap_toSpec T hT (fun a => by simp [T]), hjS]
    · intro γ A hA φ hφ hφC hφX
      have hA' : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk (Pm γ) := hA
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 hA'
      have hAe : ∀ i l, A.1 i l = ((u⁻¹ : kˣ) : k) * lgPermMat k (sg γ) i l := by
        intro i l
        have h0 : A.1 * Matrix.diagonal (fun _ => (u : k)) = lgPermMat k (sg γ) := by
          have := congrArg (fun x : GL (ULift.{u} (Fin (N + 1))) k => x.1) hu
          simp only [Matrix.GeneralLinearGroup.coe_mul] at this
          simp at this
          exact this
        have h1 : A.1 i l * (u : k) = lgPermMat k (sg γ) i l := by
          have := congrFun (congrFun h0 i) l
          rwa [Matrix.mul_diagonal] at this
        rw [← h1, mul_comm (A.1 i l) (u : k), ← mul_assoc, Units.inv_mul, one_mul]
      let ψ0 := renameGradedHom k (⇑(sg γ))
      have hψ0 := lgIrrelevant_le_rename (R := k) (sg γ)
      have hscalar : Proj.map ψ0 hψ0 = Proj.map φ hφ :=
        proj_map_eq_of_units_smul_matrix (lgPermMat k (sg γ)) u⁻¹ ψ0 φ hψ0 hφ
          (fun a => by simp [ψ0]) (fun j => by
            rw [Finset.sum_eq_single (sg γ j)]
            · simp [ψ0, lgPermMat]
            · intro b _ hb
              simp [lgPermMat, Ne.symm hb]
            · simp) hφC
          (fun j => by
            rw [hφX]
            exact Finset.sum_congr rfl fun l _ => by rw [hAe])
      let φγ := renameGradedHom k
        (⇑(MulAction.toPerm (MulOpposite.op γ : Gᵐᵒᵖ) : Equiv.Perm Λ))
      have hφγ := lgIrrelevant_le_rename (R := k)
        (MulAction.toPerm (MulOpposite.op γ : Gᵐᵒᵖ) : Equiv.Perm Λ)
      have hmain := hj γ φγ hφγ (fun a => by simp [φγ]) (fun I => by simp [φγ])
      have hcomm : T.comp ψ0 = φγ.comp T := by
        rw [renameGradedHom_comp, renameGradedHom_comp]
        congr 1
        funext i
        simp [sg]
      have hcalc : Proj.map T hT ≫ Proj.map ψ0 hψ0 = Proj.map φγ hφγ ≫ Proj.map T hT :=
        calc Proj.map T hT ≫ Proj.map ψ0 hψ0 = Proj.map (T.comp ψ0) _ :=
              (Proj.map_comp ψ0 T hψ0 hT).symm
          _ = Proj.map (φγ.comp T) _ := projMap_congr _ _ _ _ hcomm
          _ = Proj.map φγ hφγ ≫ Proj.map T hT := Proj.map_comp T φγ hT hφγ
      rw [← Category.assoc, hmain, Category.assoc, Category.assoc, ← hscalar, hcalc]
  · have hZe : IsEmpty Z := ⟨fun z => hne (by
      obtain ⟨i, _⟩ := Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation.exists_mem_basicOpen_X
        (k := k) (j.base z)
      exact ⟨i⟩)⟩
    have hI := isInitialOfIsEmpty (X := Z)
    exact ⟨0, 1, hI.to _, inferInstance, hI.hom_ext _ _, fun γ A hA φ hφ _ _ => hI.hom_ext _ _⟩

end Main

/-- **Equivariant graph embedding.** Let `g : Z ⟶ B` be a morphism of projective varieties over a
field `k` and let a finite group `G` act on `Z` by automorphisms `α` over `B`. Then there are `N`,
a homomorphism `ρ : G →* PGL_{N+1}(k)` and a closed immersion `i : Z ⟶ ℙ^N_k ×_k B` over `B`
such that for every `γ ∈ G` and every invertible matrix `A` representing `ρ γ`, the automorphism
`α γ` of `Z` corresponds under `i` to the automorphism `Proj.map φ_A × 𝟙_B` of `ℙ^N_k ×_k B`,
where `φ_A` is the linear substitution `xⱼ ↦ ∑ₗ Aⱼₗ xₗ`. -/
@[mmp "lem_tzn1_lg_equivariant_embedding"]
public theorem exists_pgl_equivariant_closedImmersion {k : Type u} [Field k] {Z B : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)} (hZ : IsProjectiveVariety k sZ)
    (hB : IsProjectiveVariety k sB) (g : Z ⟶ B) (hg : g ≫ sB = sZ)
    {G : Type v} [Group G] [Finite G] (α : G →* Aut Z) (hα : ∀ γ, (α γ).asIso.hom ≫ g = g) :
    ∃ (N : ℕ) (ρ : G →* Matrix.ProjGenLinGroup (ULift.{u} (Fin (N + 1))) k)
      (i : Z ⟶ pullback (ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB),
      IsClosedImmersion i ∧ i ≫ pullback.snd _ _ = g ∧
      ∀ (γ : G) (A : GL (ULift.{u} (Fin (N + 1))) k), Matrix.ProjGenLinGroup.mk A = ρ γ →
        ∃ (φ : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k →+*ᵍ
              MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k)
          (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule _ k) ≤
              HomogeneousIdeal.map φ
                (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule _ k)))
          (σ : pullback (ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB ⟶
              pullback (ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB),
          (∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
          (∀ j, φ (MvPolynomial.X j) =
              ∑ l, MvPolynomial.C (A.1 j l) * MvPolynomial.X l) ∧
          σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Proj.map φ hφ ∧
          σ ≫ pullback.snd _ _ = pullback.snd _ _ ∧
          (α γ).asIso.hom ≫ i = i ≫ σ := by
  classical
  have hw : ∀ γ, (α γ).asIso.hom ≫ sZ = sZ := fun γ => by rw [← hg, ← Category.assoc, hα]
  let f : ∀ γ : G, Over.mk sZ ≅ Over.mk sZ := fun γ => Over.isoMk (α γ).asIso (hw γ)
  let ρ' : G →* Aut (Over.mk sZ) :=
    { toFun := fun γ => Aut.of (f γ)
      map_one' := by
        apply Aut.ext
        apply Iso.ext
        apply Over.OverMorphism.ext
        change (α 1).asIso.hom = 𝟙 Z
        rw [map_one]
        rfl
      map_mul' := fun γ δ => by
        apply Aut.ext
        apply Iso.ext
        apply Over.OverMorphism.ext
        change (α (γ * δ)).asIso.hom = (α δ).asIso.hom ≫ (α γ).asIso.hom
        rw [map_mul]
        rfl }
  obtain ⟨N, ρ, j, hjc, hjS, hj⟩ := lg_main hZ.isProjective ρ'
  haveI := hB.toIsVariety
  have hji : j ≫ ProjSpace.toSpec k (ULift.{u} (Fin (N + 1))) = g ≫ sB := by rw [hjS, hg]
  let i : Z ⟶ pullback (ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB :=
    pullback.lift j g hji
  have hi₁ : i ≫ pullback.fst _ _ = j := pullback.lift_fst _ _ _
  have hi₂ : i ≫ pullback.snd _ _ = g := pullback.lift_snd _ _ _
  refine ⟨N, ρ, i, ?_, hi₂, ?_⟩
  · haveI : IsClosedImmersion (i ≫ pullback.fst _ _) := by
      rw [hi₁]
      exact hjc
    exact IsClosedImmersion.of_comp i (pullback.fst _ _)
  · intro γ A hA
    obtain ⟨φ, hφ, hC, hX⟩ := exists_linSubst A
    have hσ : (pullback.fst (ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB ≫
        Proj.map φ hφ) ≫ ProjSpace.toSpec k (ULift.{u} (Fin (N + 1))) =
        pullback.snd _ _ ≫ sB := by
      rw [Category.assoc, lgProjMap_toSpec φ hφ hC, pullback.condition]
    let σ := pullback.lift (pullback.fst _ _ ≫ Proj.map φ hφ) (pullback.snd _ _) hσ
    have hσ₁ : σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Proj.map φ hφ :=
      pullback.lift_fst _ _ _
    have hσ₂ : σ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    refine ⟨φ, hφ, σ, hC, hX, hσ₁, hσ₂, ?_⟩
    have hjγ := hj γ A hA φ hφ hC hX
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hσ₁, ← Category.assoc i, hi₁]
      exact hjγ
    · rw [Category.assoc, Category.assoc, hσ₂, hi₂, hα]

end MMP.Mori
