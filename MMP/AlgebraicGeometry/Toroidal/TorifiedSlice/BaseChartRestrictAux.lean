module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.DropUnitBaseCoordinatesAux
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux

/-!
Global sections of spectra and units of monoid algebras, used to restrict a base chart to the
complement of some coordinate hyperplanes (`BaseChartRestrict.lean`).
-/

@[expose] public section

namespace MMP.BaseChartRestrict

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




theorem appTop_toSpecΓ_comp_specMap (X : Scheme.{u}) (R : CommRingCat.{u})
    (f : R ⟶ Γ(X, ⊤)) (x : R) :
    (X.toSpecΓ ≫ Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = f x := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso R).inv (Spec.map f).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

theorem appTop_specMap_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso R).inv, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]

theorem isUnit_appTop_mapDomain_single {k : Type u} [Field k] {G : Type u}
    [AddCommMonoid G] (N : Type u) [AddCommMonoid N] (θ : N →+ G) (n : N)
    (hn : IsAddUnit (θ n)) :
    IsUnit ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k N))).inv
        (AddMonoidAlgebra.single n 1))) := by
  rw [appTop_specMap_ΓSpecIso_inv]
  obtain ⟨w, hw⟩ := hn
  refine IsUnit.map _ ?_
  have : (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
      (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.of' k G (w : G) := by
    simp [AddMonoidAlgebra.of', hw]
  rw [this]
  exact MMP.DropUnitBaseCoordinates.isUnit_of'_addUnit w


end MMP.BaseChartRestrict
