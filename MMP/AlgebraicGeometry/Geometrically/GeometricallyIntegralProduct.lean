module
public import Mathlib
public import MMP.Attr

/-!
# Products with a geometrically integral scheme over a field

Let `K` be a field, `P` a geometrically integral `K`-scheme and `Q` an integral, locally
Noetherian `K`-scheme. Then the fibre product `P ×_K Q` is integral.

It is reduced because `P` is geometrically reduced and flat over `K` and `Q` is reduced and
locally Noetherian. It is irreducible because `P` is geometrically irreducible, every morphism
to the spectrum of a field is universally open, and `Q` is irreducible.

## Main results

* `AlgebraicGeometry.isIntegral_pullback_of_geometricallyIntegral`: the statement above.

## Implementation notes

The source assumes that `K` has characteristic zero, that `P` is of finite type over `K`, and
that `Q` is of finite type over `K` or the spectrum of a field extension of `K`. Neither the
characteristic nor the finiteness of `P` is used. Both alternatives for `Q` imply that `Q` is
locally Noetherian, which is the hypothesis assumed here.

## References

* [Stacks Project, Tag 035Z](https://stacks.math.columbia.edu/tag/035Z)
* [Stacks Project, Tag 038F](https://stacks.math.columbia.edu/tag/038F)
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Let `K` be a field, `f : P ⟶ Spec K` geometrically integral and `g : Q ⟶ Spec K` with `Q`
integral and locally Noetherian. Then `P ×_K Q` is integral. -/
@[mmp "lem_wpos_stacks_geometrically_integral_product"]
public theorem isIntegral_pullback_of_geometricallyIntegral {K : Type u} [Field K]
    {P Q : Scheme.{u}} (f : P ⟶ Spec (.of K)) (g : Q ⟶ Spec (.of K)) [GeometricallyIntegral f]
    [IsIntegral Q] [IsLocallyNoetherian Q] :
    IsIntegral (pullback f g) := by
  have : IrreducibleSpace (pullback f g : Scheme.{u}) := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end AlgebraicGeometry
