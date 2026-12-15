module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
Helpers of card `lem_bsl_morphism_near_divisor_image`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_morphism_near_divisor_image` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_morphism_near_divisor_image

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





lemma isDominant_homOfLE {X : Scheme.{u}} {B V : X.Opens} (hV : Dense (V : Set X))
    (h : V ≤ B) : IsDominant (X.homOfLE h) :=
  Opens.isDominant_homOfLE hV h

end Helpers_lem_bsl_morphism_near_divisor_image
