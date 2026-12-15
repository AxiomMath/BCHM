module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPairProdAux

/-!
Smooth morphisms are open, used to show that the projection of a base change is surjective
(`MMP/AlgebraicGeometry/Toroidal/BaseChange/SurjectiveProjection.lean`).
-/

@[expose] public section

namespace MMP.BaseChangeSurjectiveProjection

universe u

open CategoryTheory AlgebraicGeometry Limits





/-- A smooth morphism is an open map. -/
theorem isOpenMap_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    IsOpenMap f := by
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

end MMP.BaseChangeSurjectiveProjection
