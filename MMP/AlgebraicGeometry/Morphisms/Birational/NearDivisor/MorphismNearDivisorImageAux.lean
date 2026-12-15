module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
Inclusions of dense opens are dominant, used to show a map near a divisor maps it onto its image.
Used in `MMP/AlgebraicGeometry/Morphisms/Birational/NearDivisor/MorphismNearDivisorImage.lean`.
-/

@[expose] public section

namespace MMP.MorphismNearDivisorImage

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





lemma isDominant_homOfLE {X : Scheme.{u}} {B V : X.Opens} (hV : Dense (V : Set X))
    (h : V ≤ B) : IsDominant (X.homOfLE h) :=
  Opens.isDominant_homOfLE hV h

end MMP.MorphismNearDivisorImage
