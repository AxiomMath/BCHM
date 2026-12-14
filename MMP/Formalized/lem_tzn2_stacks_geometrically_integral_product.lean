module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Cube.GeometricallyIntegralProduct

/-!
# Products of geometrically integral schemes over a field

Let `K` be a field and `P`, `Q` geometrically integral `K`-schemes. Then the fibre product
`P ×_K Q` is geometrically integral over `K`: it is geometrically reduced (Stacks 035Z) and
geometrically irreducible (Stacks 038F), since every morphism to the spectrum of a field is
universally open.

## Main results

* `AlgebraicGeometry.geometricallyIntegral_pullback_fst_comp`: the statement above, with the
  structure morphism of `P ×_K Q` written as `pullback.fst f g ≫ f`.

## Implementation notes

The source assumes that `K` has characteristic zero and that `P` and `Q` are of finite type
over `K`. Neither hypothesis is needed, and both are omitted.

## References

* [Stacks Project, Tag 035Z](https://stacks.math.columbia.edu/tag/035Z)
* [Stacks Project, Tag 038F](https://stacks.math.columbia.edu/tag/038F)
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Let `K` be a field and `f : P ⟶ Spec K`, `g : Q ⟶ Spec K` geometrically integral. Then the
fibre product `P ×_K Q` is geometrically integral over `K`. -/
@[mmp "lem_tzn2_stacks_geometrically_integral_product"]
public theorem geometricallyIntegral_pullback_fst_comp {K : Type u} [Field K]
    {P Q : Scheme.{u}} (f : P ⟶ Spec (.of K)) (g : Q ⟶ Spec (.of K))
    [GeometricallyIntegral f] [GeometricallyIntegral g] :
    GeometricallyIntegral (pullback.fst f g ≫ f) :=
  inferInstance

end AlgebraicGeometry
