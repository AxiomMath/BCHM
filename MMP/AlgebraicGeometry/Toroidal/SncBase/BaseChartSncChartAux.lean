module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExistsAux

/-!
Helpers of card `lem_tzn1_log_smooth_toroidal_snc_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_smooth_toroidal_snc_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_smooth_toroidal_snc_chart

universe u

open CategoryTheory AlgebraicGeometry




theorem snc_chart_stalk_eq_stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = I.stalkIdeal x :=
  le_antisymm
    (iSup_le fun U => iSup_le fun hx => le_iSup_of_le ⟨U, hx⟩ le_rfl)
    (iSup_le fun U => le_iSup_of_le U.1 (le_iSup_of_le U.2 le_rfl))


end Helpers_lem_tzn1_log_smooth_toroidal_snc_chart
