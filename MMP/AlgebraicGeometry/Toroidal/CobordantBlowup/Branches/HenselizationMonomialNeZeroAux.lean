module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_monomial_nonzerodivisor`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_monomial_nonzerodivisor` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_monomial_nonzerodivisor

universe u v₁ v₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




section MonomialAux

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap_aux' {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase_aux' {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_aux' {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_aux' sB V u ≫ affineSpaceToBase_aux' r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_aux', affineSpaceToBase_aux']
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_aux' {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_aux'.{u} (k := k) r) := by
  rw [affineSpaceToBase_aux', HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance




/-- For a flat morphism `ρ : Y ⟶ Spec R` with `R` a domain, the map `R → 𝒪_{Y,y}` is injective. -/
theorem germ_appTop_injective_aux {R : Type u} [CommRing R] [IsDomain R] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (CommRingCat.of R)) [Flat ρ] (y : Y) :
    Function.Injective (fun a : R => Y.presheaf.germ ⊤ y trivial
      (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv a))) := by
  have h1 : Function.Injective (fun a : R => (Scheme.ΓSpecIso (.of R)).inv a) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of R)) := inferInstance
  have h2 := germ_injective_of_isIntegral (Spec (CommRingCat.of R)) (U := ⊤) (ρ y) trivial
  letI : Algebra ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y)) (Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap ρ y).hom.toAlgebra
  haveI : Module.Flat ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y)) (Y.presheaf.stalk y) :=
    Flat.stalkMap ρ y
  haveI : IsLocalHom (algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y))
      (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap ρ y).hom)
  haveI : Module.FaithfullyFlat ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y))
      (Y.presheaf.stalk y) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h3 : Function.Injective (Scheme.Hom.stalkMap ρ y).hom :=
    (faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance
  have key : ∀ t, Y.presheaf.germ ⊤ y trivial (ρ.appTop t) =
      (Scheme.Hom.stalkMap ρ y).hom ((Spec (CommRingCat.of R)).presheaf.germ ⊤ (ρ y) trivial t) :=
    fun t => (Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial t).symm
  intro a b hab
  apply h1
  apply h2
  apply h3
  simp only at hab ⊢
  rw [key, key] at hab
  exact hab

end MonomialAux

end Helpers_lem_tzn1_cb_monomial_nonzerodivisor
