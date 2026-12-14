module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
Helpers of card `lem_bnv_agree_divisors`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_agree_divisors` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_agree_divisors

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





/-- An isomorphism of schemes preserves the coheight of points. -/
theorem coheight_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    Order.coheight (f x) = Order.coheight x := by
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm


end Helpers_lem_bnv_agree_divisors
