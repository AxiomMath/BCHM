module
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Flat morphisms locally of finite presentation are open

A flat morphism of schemes `f : X ⟶ Y` which is locally of finite presentation is an open map
on underlying topological spaces. Since smooth and étale morphisms are flat and locally of
finite presentation, every smooth morphism and every étale morphism is an open map; for such
`f` the hypotheses below are found by instance search.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isOpenMap_of_flat`: a flat morphism locally of finite
  presentation is an open map.

## References

* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
-/

namespace AlgebraicGeometry

/-- A flat morphism of schemes which is locally of finite presentation is an open map.
In particular smooth and étale morphisms are open maps. -/
@[mmp "lem_tsr_lib_etale_open"]
public theorem Scheme.Hom.isOpenMap_of_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] : IsOpenMap f :=
  Scheme.Hom.isOpenMap f

end AlgebraicGeometry
