module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
Composition of morphisms with dense image, used to find log terminal models agreeing near a divisor.
Used in `MMP/AlgebraicGeometry/MMP/Nonvanishing/PltDatum/FamilyGerm.lean`.
-/

@[expose] public section

namespace MMP.PltDatumFamilyGerm

open CategoryTheory AlgebraicGeometry






/-- Composition of dominant rational maps depends only on the first map. -/
theorem comp_congr_aux {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} (h : f = f') [f.IsDominant] [f'.IsDominant] (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

end MMP.PltDatumFamilyGerm
