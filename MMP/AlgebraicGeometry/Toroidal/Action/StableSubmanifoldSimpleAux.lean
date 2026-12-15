module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_submanifold_simple`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_submanifold_simple` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_submanifold_simple

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial




section SubmanifoldSimpleHelpers

/-! ### Henselizations -/





/-- A commutative square of schemes gives a commutative square of stalks, up to the canonical
identifications of stalks at equal points. -/
theorem stalk_square_sm {P Hs W' Ux' : Scheme.{u}} (φ2 : P ⟶ Hs) (ιH : Hs ⟶ W')
    (ιI : P ⟶ Ux') (φ1 : Ux' ⟶ W') (hsq : φ2 ≫ ιH = ιI ≫ φ1) {y2 : P} {y : Hs}
    (hy : φ2 y2 = y) (hx : φ1 (ιI y2) = ιH y) (t : W'.presheaf.stalk (ιH y)) :
    (φ2.stalkMap y2).hom ((Hs.presheaf.stalkCongr (.of_eq hy)).inv.hom ((ιH.stalkMap y).hom t)) =
      (ιI.stalkMap y2).hom ((φ1.stalkMap (ιI y2)).hom
        ((W'.presheaf.stalkCongr (.of_eq hx)).inv.hom t)) := by
  subst hy
  have h1 := Scheme.Hom.stalkMap_congr_hom (φ2 ≫ ιH) (ιI ≫ φ1) hsq y2
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
  have h2 := congrArg (fun g => g.hom t) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 : (Hs.presheaf.stalkCongr (.of_eq (rfl : φ2 y2 = φ2 y2))).inv.hom = RingHom.id _ := by
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  rw [h3, RingHom.id_apply]
  refine Eq.trans h2 ?_
  rfl

/-- The stalk maps of a morphism `A` of `Z` and `A'` of `X` with `A ≫ ι = ι ≫ A'` commute with the
stalk map of `ι`, after the identifications of stalks at fixed points. -/
theorem stalk_comm_sm {Z X : Scheme.{u}} (ι : Z ⟶ X) (A : Z ⟶ Z) (A' : X ⟶ X)
    (hsq : A ≫ ι = ι ≫ A') (z : Z) (hA : A z = z) (hA' : A' (ι z) = ι z)
    (t : X.presheaf.stalk (ι z)) :
    ((Z.presheaf.stalkCongr (.of_eq hA.symm)).hom ≫ A.stalkMap z).hom ((ι.stalkMap z).hom t) =
      (ι.stalkMap z).hom
        (((X.presheaf.stalkCongr (.of_eq hA'.symm)).hom ≫ A'.stalkMap (ι z)).hom t) := by
  have h := stalk_square_sm A ι ι A' hsq hA hA' t
  have e1 : (Z.presheaf.stalkCongr (.of_eq hA)).inv = (Z.presheaf.stalkCongr (.of_eq hA.symm)).hom := by
    rw [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkCongr_hom]
  have e2 : (X.presheaf.stalkCongr (.of_eq hA')).inv =
      (X.presheaf.stalkCongr (.of_eq hA'.symm)).hom := by
    rw [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkCongr_hom]
  rw [e1, e2] at h
  simpa using h

/-! ### Log smooth schemes are locally of finite type -/

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap_sm {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase_sm {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_sm {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_sm sB V u ≫ affineSpaceToBase_sm r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_sm, affineSpaceToBase_sm]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_sm {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_sm.{u} (k := k) r) := by
  rw [affineSpaceToBase_sm, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance






end SubmanifoldSimpleHelpers

end Helpers_lem_tzn1_qt_submanifold_simple
