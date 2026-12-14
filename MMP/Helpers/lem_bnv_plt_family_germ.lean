module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
Helpers of card `lem_bnv_plt_family_germ`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_family_germ` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_family_germ

open CategoryTheory AlgebraicGeometry






/-- Composition of dominant rational maps depends only on the first map. -/
theorem comp_congr_aux {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} (h : f = f') [f.IsDominant] [f'.IsDominant] (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

end Helpers_lem_bnv_plt_family_germ
