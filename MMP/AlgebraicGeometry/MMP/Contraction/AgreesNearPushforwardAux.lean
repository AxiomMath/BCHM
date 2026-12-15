module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
Coheight is preserved by isomorphisms, used to show that agreeing birational contractions transport
push-forwards of divisors (`MMP/AlgebraicGeometry/MMP/Contraction/AgreesNearPushforward.lean`).
-/

@[expose] public section

namespace MMP.AgreesNearPushforward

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


end MMP.AgreesNearPushforward
