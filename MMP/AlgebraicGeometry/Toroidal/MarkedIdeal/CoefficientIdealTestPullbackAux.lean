module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_mk_functorial_coefficient`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_mk_functorial_coefficient` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_mk_functorial_coefficient

universe u

open CategoryTheory AlgebraicGeometry
variable {X Y : Scheme.{u}}






theorem comap_iSup_sheaf (g : Y ⟶ X) {ι : Sort*}
    (J : ι → X.IdealSheafData) : (⨆ i, J i).comap g = ⨆ i, (J i).comap g :=
  (Scheme.IdealSheafData.map_gc g).l_iSup






end Helpers_lem_tzn1_mk_functorial_coefficient
