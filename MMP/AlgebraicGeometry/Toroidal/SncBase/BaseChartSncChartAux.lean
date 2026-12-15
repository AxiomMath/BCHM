module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExistsAux

/-!
The stalk ideal of an snc chart, used to show that a base chart vanishing at a point is an snc chart
(`BaseChartSncChart.lean`).
-/

@[expose] public section

namespace MMP.BaseChartSncChart

universe u

open CategoryTheory AlgebraicGeometry




theorem snc_chart_stalk_eq_stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = I.stalkIdeal x :=
  le_antisymm
    (iSup_le fun U => iSup_le fun hx => le_iSup_of_le ⟨U, hx⟩ le_rfl)
    (iSup_le fun U => le_iSup_of_le U.1 (le_iSup_of_le U.2 le_rfl))


end MMP.BaseChartSncChart
