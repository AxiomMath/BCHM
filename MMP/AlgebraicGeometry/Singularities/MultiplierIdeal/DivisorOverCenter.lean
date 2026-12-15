module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver

/-!
# The centre of a divisor over a smooth variety

A divisor over a smooth variety `X` over a field `k` is a triple `D = (Y, f, E)` of a smooth
variety `Y`, a proper birational morphism `f : Y ⟶ X` and a prime divisor `E ⊆ Y`. The *centre*
of `D` on `X` is the closure of `f(E)`, a closed irreducible subset of `X` whose generic point is
the image under `f` of the generic point of `E`.

## Main definitions

* `Flips.SmoothProperDivisorOver.center`: the centre `closure (f(E))` of `D` on `X`.

## Implementation notes

The centre is that of the underlying divisor `Mori.DivisorOver`, so
`Mori.DivisorOver.center_eq_closure_genericPoint` and `Mori.DivisorOver.isGenericPoint_center`
describe its generic point. Since `f` is proper, `f(E)` is already closed, and the centre agrees
with `Flips.ProperDivisorOver.center` by `Flips.ProperDivisorOver.center_eq_toDivisorOver_center`.
Neither the smoothness of `X` nor that of `Y` plays a role in the definition.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapters 9 and 11
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.SmoothProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- The *centre* `closure (f(E))` on `X` of a divisor `D = (Y, f, E)` over `X`, a closed
irreducible subset of `X` whose generic point is the image under `f` of the generic point of
`E`. -/
@[mmp "def_ami_centre"]
public abbrev center (D : SmoothProperDivisorOver k sX) : TopologicalSpace.IrreducibleCloseds X :=
  D.toDivisorOver.center

end MMP.Flips.SmoothProperDivisorOver

end
