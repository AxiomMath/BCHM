module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth

/-!
# Normal schemes over a perfect field are geometrically normal

Let `k` be a perfect field and `X` a normal scheme over `k`. Then for every field extension
`L / k` the base change `X ×_{Spec k} Spec L` is normal. Indeed every extension of a perfect field
is separable, and normality is preserved by base change along a separable field extension.

## Main results

* `AlgebraicGeometry.isNormal_pullback_of_perfectField`: the statement above.

## Implementation notes

The source states the result for a normal integral scheme `X` proper over `k`. Neither
integrality nor properness is needed, so the statement is for an arbitrary normal scheme `X`
with a morphism `X ⟶ Spec k`. The base change is the pullback of `X ⟶ Spec k` along
`Spec L ⟶ Spec k`.

## References

* [Stacks Project, Tag 038O and Tag 0C3M][stacks-project]
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- **Normal schemes over a perfect field are geometrically normal.** If `k` is a perfect field
and `X` is a normal scheme over `k`, then `X ×_{Spec k} Spec L` is normal for every field
extension `L / k`. -/
@[mmp "lem_bfd_stacks_geometrically_normal"]
public theorem isNormal_pullback_of_perfectField (k L : Type u) [Field k] [PerfectField k]
    [Field L] [Algebra k L] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsNormal X] :
    IsNormal (pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  haveI := Algebra.isSeparableExtension_of_perfectField k L
  isNormal_pullback_of_isSeparableExtension k L sX

end AlgebraicGeometry
