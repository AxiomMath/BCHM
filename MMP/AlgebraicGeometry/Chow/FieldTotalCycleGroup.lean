module
public import MMP.AlgebraicGeometry.Chow.FieldCycleGroup

/-!
# The group of cycles on a scheme over a field

Let `X` be a scheme locally of finite type over a field `K`, with structure morphism
`sX : X ⟶ Spec (.of K)`. The group of cycles on `X` is the direct sum, over all integers `k`, of
the groups `Chow.FieldCycleGroup K sX k` of `k`-cycles on `X`.

## Main definitions

* `Chow.FieldTotalCycleGroup K sX`: the group of cycles on `X`.

## Implementation notes

The direct sum is indexed by all `k : ℤ`, as `Chow.FieldCycleGroup` is. The summands with `k < 0`
are zero, since every integral closed subscheme of `X` has nonnegative dimension. No upper bound is
imposed on `k`, since `X` may have integral closed subschemes of arbitrarily large dimension.

## References

* [Stacks Project, Tag 02QR](https://stacks.math.columbia.edu/tag/02QR)
-/

@[expose] noncomputable section

open AlgebraicGeometry DirectSum

universe u

namespace MMP.Chow

/-- The group of cycles on a scheme `X` locally of finite type over a field `K`, with structure
morphism `sX`: the direct sum over `k : ℤ` of the groups `FieldCycleGroup K sX k` of `k`-cycles
on `X`. -/
@[mmp "def_c01_total_cycle_group"]
public abbrev FieldTotalCycleGroup (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    [LocallyOfFiniteType sX] : Type u :=
  ⨁ k : ℤ, FieldCycleGroup K sX k

end MMP.Chow

end
