module
public import MMP.AlgebraicGeometry.Chow.FieldCycleGroup
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.Devissage

/-!
# The cycle of a subvariety

Let `X` be a scheme locally of finite type over a field `K`, and let `Z_k X` be the group of
`k`-cycles on `X`, `FieldCycleGroup`. A `k`-dimensional subvariety `V` of `X` (an integral closed
subscheme) is the same thing as an irreducible closed subset of `X` whose δ-dimension is `k`, and
it is determined by its generic point. Its cycle `[V] ∈ Z_k X` is the basis element corresponding
to `V`: the cycle with coefficient `1` at the generic point of `V` and `0` elsewhere. For
`α ∈ Z_k X`, the coefficient of `V` in `α` is the value of `α`, as a function on `X`, at the
generic point of `V`.

## Main definitions

* `subvarietyCycle`: the cycle `[V] ∈ Z_k X` of a `k`-dimensional subvariety `V`.

## Implementation notes

A subvariety is recorded as an irreducible closed subset `V : IrreducibleCloseds X`; its
δ-dimension is `Stacks.Chow.deltaDimension` for `Stacks.Chow.fieldChowSituation K`. The cycle
`[V]` is `Stacks.Chow.pointCycle` at the generic point of `V`, so `Stacks.Chow.pointCycle_apply`
computes its coefficients. The coefficient of `V` in a cycle `α` is
`(α : AlgebraicCycle X ℤ) V.isIrreducible.genericPoint`, ordinary function application, and needs
no definition of its own.

## References

* [W. Fulton, *Intersection Theory*, §1.3][fulton1998]
* [Stacks Project, Tag 02QR](https://stacks.math.columbia.edu/tag/02QR)
-/

@[expose] noncomputable section

open AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Chow

/-- The cycle `[V] ∈ Z_k X` of a `k`-dimensional subvariety `V` of a scheme `X` locally of finite
type over a field `K`: the basis element of the group of `k`-cycles with coefficient `1` at the
generic point of `V` and `0` elsewhere. The coefficient of `V` in a cycle `α` is the value of `α`
at the generic point of `V`. -/
@[mmp "not_c01_cycle_of_subvariety"]
public abbrev subvarietyCycle (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    [LocallyOfFiniteType sX] {k : ℤ} (V : IrreducibleCloseds X)
    (hV : Stacks.Chow.deltaDimension (Stacks.Chow.fieldChowSituation K) sX V = k) :
    FieldCycleGroup K sX k :=
  Stacks.Chow.pointCycle (Stacks.Chow.fieldChowSituation K) sX k V.isIrreducible.genericPoint hV

end MMP.Chow
