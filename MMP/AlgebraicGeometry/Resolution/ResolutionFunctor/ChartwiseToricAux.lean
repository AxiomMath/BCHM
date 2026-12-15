module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
Helpers of card `lem_tsr_res2_br_chartwise`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_br_chartwise` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_br_chartwise

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Mori TensorProduct




section UniverseLift

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N] {M₀ : Type} {M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]




lemma mapDomain_id' {R M : Type*} [Semiring R] (y : AddMonoidAlgebra R M) :
    AddMonoidAlgebra.mapDomain (id : M → M) y = y := by
  change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain id y.coeff) = y
  rw [Finsupp.mapDomain_id]

section LiftIso

variable (p : M₀ →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M₁ ≃ₗ[ℤ] M₀) (S : Set (ℝ ⊗[ℤ] N))





end LiftIso

end UniverseLift



/-- A fibre product is unchanged, up to isomorphism over the second factor, by an isomorphism of
the base. -/
theorem exists_iso_pullback_comp_iso {A B B' C : Scheme.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (e : B ≅ B') (g' : C ⟶ B') (hg : g ≫ e.hom = g') :
    ∃ ψ : pullback f g ≅ pullback (f ≫ e.hom) g',
      ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst hg
  refine ⟨⟨pullback.map f g (f ≫ e.hom) (g ≫ e.hom) (𝟙 _) (𝟙 _) e.hom (by simp) (by simp),
    pullback.map (f ≫ e.hom) (g ≫ e.hom) f g (𝟙 _) (𝟙 _) e.inv (by simp) (by simp), ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp
  · simp

abbrev pid (N : Type) [AddCommGroup N] : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N :=
  LinearMap.id







/-- Through a morphism `c` to a fibre product `X_σ ×_A V`, the two structure morphisms to
`Spec k` agree. -/
theorem comp_fst_structure {k : Type u} [Field k] {W Xs A V : Scheme.{u}}
    {ξ : Xs ⟶ A} {z : V ⟶ A} (c : W ⟶ pullback ξ z) (pA : A ⟶ Spec (.of k))
    (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV) (sσ : Xs ⟶ Spec (.of k)) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]

end Helpers_lem_tsr_res2_br_chartwise
