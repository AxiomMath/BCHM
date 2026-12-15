module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero

/-!
Geometric reducedness gives reducedness, used to show that chart-wise weak semistability gives weak
semistability with reduced fibres (`OfChartwise.lean`).
-/

@[expose] public section

namespace MMP.WeaklySemistableOfChartwise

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

end MMP.WeaklySemistableOfChartwise
