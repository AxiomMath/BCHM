module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

/-!
# Smoothness descends along smooth surjections

Let `f : X ⟶ Y` and `q : Y ⟶ S` be morphisms of schemes. If `f` is smooth and surjective and
`f ≫ q` is smooth, then `q` is smooth.

## Main results

* `smooth_of_surjective_of_smooth_comp`: `q` is smooth when `f` is smooth and surjective and
  `f ≫ q` is smooth.

## Implementation notes

Stacks Tag 02K5 also assumes that `q` is locally of finite presentation. This hypothesis is not
needed: it follows from the others, since local finite presentation descends along the smooth
surjection `f`.

## References

* [The Stacks Project, Tag 02K5][stacks-project]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- Smoothness descends along smooth surjections: if `f : X ⟶ Y` is smooth and surjective and
`f ≫ q` is smooth, then `q : Y ⟶ S` is smooth. -/
@[mmp "lem_tzn2_stacks_smooth_descent"]
public theorem smooth_of_surjective_of_smooth_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] [Smooth f] [Smooth (f ≫ q)] : Smooth q :=
  Stacks.Smooth.smooth_of_comp_surjective_smooth f q

end MMP
