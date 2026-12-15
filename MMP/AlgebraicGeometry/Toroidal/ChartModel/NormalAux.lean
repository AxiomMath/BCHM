module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents

/-!
Normality of affine spaces over normal schemes, used for normality of the toroidal chart model
(`MMP/AlgebraicGeometry/Toroidal/ChartModel/Normal.lean`).
-/

@[expose] public section

namespace MMP.ChartModelNormal

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Relative affine space over a normal scheme is normal, since it is smooth over it. -/
lemma isNormal_affineSpace_of_isNormal (n : Type u) [Finite n] (Y : Scheme.{u})
    [IsNormal Y] : IsNormal 𝔸(n; Y) :=
  isNormal_of_smooth (𝔸(n; Y) ↘ Y)

end MMP.ChartModelNormal
