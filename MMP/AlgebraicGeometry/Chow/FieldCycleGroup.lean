module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base

/-!
# The group of `k`-cycles on a scheme over a field

Let `X` be a scheme locally of finite type over a field `K` and `k ∈ ℤ`. The group of
`k`-cycles `Z_k X` is the free abelian group on the `k`-dimensional subvarieties (integral
closed subschemes) of `X`. Integral closed subschemes correspond to their generic points, so a
`k`-cycle is a `ℤ`-valued function on `X` with locally finite support, supported on points whose
closure has dimension `k`. In particular `Z_k X = 0` for `k < 0` and for `k > dim X`.

## Main definitions

* `Chow.FieldCycleGroup K sX k`: the group `Z_k X` of `k`-cycles on `sX : X ⟶ Spec K`.

## Implementation notes

The group is `Stacks.Chow.CycleGroup`, the group of cycles of δ-dimension `k`, taken in the Chow
situation `Stacks.Chow.fieldChowSituation K`, where the δ-dimension of an integral closed subscheme
is its dimension. Its elements are sums with locally finite support, which is the right notion when
`X` is only locally of finite type. When `X` is quasi-compact, as a variety is, locally finite
support is the same as finite support, so the group is exactly the free abelian group on the
`k`-dimensional subvarieties.

## References

* [Stacks Project, Tag 02QR](https://stacks.math.columbia.edu/tag/02QR)
-/

@[expose] noncomputable section

open AlgebraicGeometry

universe u

namespace MMP.Chow

/-- The group `Z_k X` of `k`-cycles on a scheme `X` locally of finite type over a field `K`:
`ℤ`-linear combinations, with locally finite support, of the `k`-dimensional integral closed
subschemes of `X`. It is the group of cycles of δ-dimension `k` in the Chow situation of `K`, and
vanishes for `k < 0` and `k > dim X`. -/
@[mmp "def_c01_cycle_group"]
public abbrev FieldCycleGroup (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    [LocallyOfFiniteType sX] (k : ℤ) : Type u :=
  Stacks.Chow.CycleGroup (Stacks.Chow.fieldChowSituation K) sX k

end MMP.Chow
