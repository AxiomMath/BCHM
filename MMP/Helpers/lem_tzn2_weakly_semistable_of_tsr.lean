module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero

/-!
Helpers of card `lem_tzn2_weakly_semistable_of_tsr`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn2_weakly_semistable_of_tsr` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn2_weakly_semistable_of_tsr

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





open CategoryTheory.Limits in
/-- A scheme geometrically reduced over a field is reduced. -/
theorem isReduced_of_geometricallyReduced_aux {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [GeometricallyReduced f] : IsReduced X := by
  have := GeometricallyReduced.geometrically_isReduced (f := f)
  have h2 : IsReduced (pullback f (𝟙 _)) := this _ _ _ (IsPullback.of_hasPullback f (𝟙 _))
  haveI : IsIso (pullback.fst f (𝟙 (Spec (.of K)))) := inferInstance
  exact isReduced_of_isOpenImmersion (inv (pullback.fst f (𝟙 (Spec (.of K)))))

end Helpers_lem_tzn2_weakly_semistable_of_tsr
