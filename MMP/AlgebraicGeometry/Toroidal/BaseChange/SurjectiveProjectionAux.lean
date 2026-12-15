module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPairProdAux

/-!
Helpers of card `lem_tzn1_al_base_change_surjective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_base_change_surjective` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_base_change_surjective

universe u

open CategoryTheory AlgebraicGeometry Limits





/-- A smooth morphism is an open map. -/
theorem isOpenMap_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    IsOpenMap f := by
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

end Helpers_lem_tzn1_al_base_change_surjective
