module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

/-!
# Reduced schemes over a perfect field are geometrically reduced

Let `k` be a perfect field, for instance a field of characteristic zero, and `X` a reduced
scheme over `k`. Then for every field extension `L / k` the base change
`X ×_{Spec k} Spec L` is reduced.

## Main results

* `AlgebraicGeometry.isReduced_pullback_of_perfectField`: the statement above.

## Implementation notes

The source states the result for a field of characteristic zero. It holds verbatim over any
perfect field, and a field of characteristic zero is perfect (`PerfectField.ofCharZero` is an
instance), so the statement is made under `[PerfectField k]` and applies to characteristic zero
directly. The base change is the pullback of `X ⟶ Spec k` along `Spec L ⟶ Spec k`.

## References

* [Stacks Project, Tag 020I][stacks-project]
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- **Reduced schemes over a perfect field are geometrically reduced.** If `k` is a perfect
field (e.g. of characteristic zero) and `X` is a reduced scheme over `k`, then
`X ×_{Spec k} Spec L` is reduced for every field extension `L / k`. -/
@[mmp "lem_tzn2_stacks_geometrically_reduced"]
public theorem isReduced_pullback_of_perfectField (k L : Type u) [Field k] [PerfectField k]
    [Field L] [Algebra k L] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsReduced X] :
    IsReduced (pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  haveI := geometricallyReduced_of_isReduced sX
  GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback _ _)

end AlgebraicGeometry
