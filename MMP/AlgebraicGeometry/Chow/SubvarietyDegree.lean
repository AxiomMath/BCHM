module
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The degree of a morphism on a subvariety

Let `f : X ⟶ Y` be a proper morphism of schemes, `V` a subvariety (integral closed subscheme) of
`X`, and `W = f(V)` with its reduced structure, a subvariety of `Y` onto which `f` maps `V`
dominantly. The degree `deg(V/W)` is the degree `[R(V) : R(W)]` of the extension of function
fields `f^* : R(W) ↪ R(V)` when `dim W = dim V`, and `0` when `dim W < dim V`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.subvarietyDegree f x`: the degree `deg(V/W)` of `f` on the
  subvariety `V = closure {x}` of `X` with generic point `x`, over `W = closure {f x}`.

## Implementation notes

A subvariety `V` of `X` is recorded by its generic point `x`, so that `V = closure {x}` and
`R(V) = κ(x)`. Its image `W` has generic point `f x`, so `R(W) = κ(f x)` and the embedding of
function fields is the residue field map `κ(f x) → κ(x)`; the degree `[R(V) : R(W)]` is then
`Scheme.Hom.residueDegree f x`. When `f` is proper (`AlgebraicGeometry.IsProper`), `f(V)` is
closed, hence equal to `closure {f x}`; for an arbitrary morphism the definition still makes
sense with `W` the closure of `f(V)`, so no properness hypothesis is imposed. Dimensions are
Krull dimensions of the underlying closed subsets.

The definition agrees definitionally with `AlgebraicGeometry.AlgebraicCycle.mapCoeff f wX wY x`
for the dimension weights `wX z = dim (closure {z})`, so it is the coefficient appearing in
the proper pushforward `AlgebraicGeometry.AlgebraicCycle.map` of cycles.

## References

* [W. Fulton, *Intersection Theory*][fulton1998], §1.4
-/

@[expose] noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The degree `deg(V/W)` of a morphism `f : X ⟶ Y` on the subvariety `V = closure {x}` of `X`
over its image `W = closure {f x}`: the degree `[κ(x) : κ(f x)]` of the extension of function
fields `R(W) ↪ R(V)` if `dim V = dim W`, and `0` otherwise. -/
@[mmp "def_c01_degree_of_map_of_subvarieties"]
public abbrev subvarietyDegree {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
  if topologicalKrullDim (closure ({x} : Set X)) = topologicalKrullDim (closure ({f x} : Set Y))
  then f.residueDegree x else 0

end AlgebraicGeometry.Scheme.Hom
