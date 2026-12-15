module
public import MMP.AlgebraicGeometry.Chow.FieldTotalCycleGroup
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardChow.Functoriality

/-!
# Proper push-forward of cycles

Let `f : X ⟶ Y` be a proper morphism of schemes locally of finite type over a field `K`. For each
`k ∈ ℤ` the proper push-forward `f_* : Z_k X → Z_k Y` is the group homomorphism sending the cycle
`[V]` of a `k`-dimensional subvariety `V` of `X` to `deg(V/f(V)) [f(V)]`, where `deg(V/f(V))` is
the degree of the extension of function fields `R(f(V)) ↪ R(V)` when `dim f(V) = dim V` and `0`
otherwise. On the group of all cycles `Z_* X = ⨁_k Z_k X` the push-forward is the direct sum of
these homomorphisms.

## Main definitions

* `fieldTotalProperPushforward`: the push-forward `f_* : Z_* X →+ Z_* Y` of cycles along a proper
  `K`-morphism `f`.

## Implementation notes

The push-forward on `k`-cycles is `Stacks.Chow.properPushforwardHom` for the Chow situation
`Stacks.Chow.fieldChowSituation K`. Its coefficient at a point `y` of `Y` is the locally finite
sum, over the points `x` of the fibre `f⁻¹ {y}`, of the coefficient at `x` times `[κ(x) : κ(y)]`
when `x` and `y` have the same dimension, and `0` otherwise
(`Stacks.Chow.properPushforward_apply`). On the prime cycle of `V`, with generic point `x`, this is
`AlgebraicGeometry.Scheme.Hom.subvarietyDegree f x` times the prime cycle of
`f(V) = closure {f x}`, which is closed since `f` is proper. The push-forward on `Z_* X` is the
direct sum `DirectSum.map` of the push-forwards on the summands.

## References

* [W. Fulton, *Intersection Theory*][fulton1998], §1.4
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
-/

@[expose] noncomputable section

open AlgebraicGeometry CategoryTheory DirectSum

universe u

namespace MMP.Chow

/-- The proper push-forward `f_* : Z_* X →+ Z_* Y` of cycles along a proper morphism
`f : X ⟶ Y` of schemes locally of finite type over a field `K`: the direct sum over `k` of
the push-forwards `Z_k X →+ Z_k Y`, which send the cycle `[V]` of a `k`-dimensional
subvariety `V` to `deg(V/f(V)) [f(V)]`. -/
@[mmp "def_c01_proper_pushforward_cycles"]
public abbrev fieldTotalProperPushforward (K : Type u) [Field K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) [LocallyOfFiniteType sX] (sY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [IsProper f] (hf : f ≫ sY = sX) :
    FieldTotalCycleGroup K sX →+ FieldTotalCycleGroup K sY :=
  DirectSum.map fun k ↦
    Stacks.Chow.properPushforwardHom (Stacks.Chow.fieldChowSituation K) sX sY f hf k

end MMP.Chow

end
