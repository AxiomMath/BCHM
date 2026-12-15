module

public import Mathlib
public import MMP.Attr

/-!
Pullback of a supremum of ideal sheaves, used to show that coefficient ideals pull back along test
morphisms (`MMP/AlgebraicGeometry/Toroidal/MarkedIdeal/CoefficientIdealTestPullback.lean`).
-/

@[expose] public section

namespace MMP.CoefficientIdealTestPullback

universe u

open CategoryTheory AlgebraicGeometry
variable {X Y : Scheme.{u}}






theorem comap_iSup_sheaf (g : Y ⟶ X) {ι : Sort*}
    (J : ι → X.IdealSheafData) : (⨆ i, J i).comap g = ⨆ i, (J i).comap g :=
  (Scheme.IdealSheafData.map_gc g).l_iSup






end MMP.CoefficientIdealTestPullback
