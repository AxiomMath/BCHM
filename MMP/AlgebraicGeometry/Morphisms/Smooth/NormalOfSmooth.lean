module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents

/-!
# Smooth over normal is normal

If `f : X ⟶ Y` is a smooth morphism of schemes and `Y` is normal (every stalk is an integrally
closed domain), then `X` is normal.

## Main results

* `AlgebraicGeometry.IsNormal.of_smooth`: a scheme smooth over a normal scheme is normal.

## Implementation notes

The source states this for schemes locally of finite type over `ℂ`; that hypothesis plays no
role, and the statement is made for arbitrary schemes.

## References

* [Stacks, Tag 033C]
-/

open CategoryTheory

namespace AlgebraicGeometry

/-- A scheme smooth over a normal scheme is normal. -/
@[mmp "lem_tzn1_qt_smooth_normal"]
public theorem IsNormal.of_smooth {X Y : Scheme} (f : X ⟶ Y) [Smooth f] [IsNormal Y] :
    IsNormal X := by
  exact isNormal_of_smooth f

end AlgebraicGeometry
