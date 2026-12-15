module
public import MMP.AlgebraicGeometry.Chow.FieldCycleGroup
public import StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction.PrincipalDivisorFamily
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.ComponentPushforward

/-!
# The cycle of the divisor of a rational function on a subvariety

Let `X` be a scheme locally of finite type over a field `K`, let `W` be a `(k+1)`-dimensional
subvariety of `X` (an integral closed subscheme) and let `r ∈ R(W)^*` be a nonzero rational
function on `W`. The `k`-cycle of the divisor of `r` is
`[div(r)] = ∑_V ord_V(r) [V] ∈ Z_k X`,
the sum over the codimension-one subvarieties `V` of `W`, where `ord_V` is the order of vanishing
along `V` (`AlgebraicGeometry.Scheme.ordHom`, or its integer-valued form
`AlgebraicGeometry.Scheme.ord`). The `V` with `ord_V(r) ≠ 0` form a locally finite family, which
is finite when `W` is quasi-compact (for instance when `W` is a variety).

## Main definitions

* `divCycle`: the cycle `[div(r)] ∈ Z_k X`.

## Implementation notes

The subvariety `W` is an ideal sheaf `W : X.IdealSheafData` whose closed subscheme
`W.subscheme` is integral, and `R(W)` is its function field `W.subscheme.functionField`. On `W` the
divisor of `r` is the cycle `z ↦ ord_z(r)` (`Stacks.Chow.principalCycle`), whose coefficient at a
point of `W` is `AlgebraicGeometry.Scheme.ord r z`; this vanishes unless `z` is the generic point
of a codimension-one subvariety of `W`. The cycle `[div(r)]` on `X` is its pushforward along the
closed immersion `W.subschemeι` (`Stacks.Chow.closedSubschemeCyclePushforward`), which keeps
the coefficients and moves them to the corresponding points of `X`. That it has dimension `k` is
`Stacks.Chow.principalDivisorPushforward_mem_cyclesOfDimension`, applied to the rational function
corresponding to `r` under `Stacks.Chow.rationalFunctionsEquivFunctionField`.

## References

* [W. Fulton, *Intersection Theory*, §1.3][fulton1998]
* [Stacks Project, Tag 02RN](https://stacks.math.columbia.edu/tag/02RN)
-/

@[expose] noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Chow

/-- The `k`-cycle `[div(r)] = ∑_V ord_V(r) [V] ∈ Z_k X` of a nonzero rational function `r` on a
`(k+1)`-dimensional subvariety `W` of a scheme `X` locally of finite type over a field `K`. Here
`W` is an integral closed subscheme, given by its ideal sheaf, and `r` is a unit of its function
field; the coefficient of `[div(r)]` at the generic point of a codimension-one subvariety `V` of
`W` is the order of vanishing `ord_V(r)`, and all other coefficients are zero. -/
@[mmp "def_c01_div_cycle"]
public def divCycle (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    [LocallyOfFiniteType sX] {k : ℤ} (W : X.IdealSheafData) [IsIntegral W.subscheme]
    (hW : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K) (W.subschemeι ≫ sX) =
      WithBotTop.coe (k + 1))
    (r : W.subscheme.functionFieldˣ) : FieldCycleGroup K sX k :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (W.subschemeι ≫ sX)
  ⟨Stacks.Chow.closedSubschemeCyclePushforward (Stacks.Chow.fieldChowSituation K) sX W
      (Stacks.Chow.principalCycle W.subscheme r), by
    have h := Stacks.Chow.principalDivisorPushforward_mem_cyclesOfDimension
      (Stacks.Chow.fieldChowSituation K) sX k W inferInstance hW
      (Units.map (Stacks.Chow.rationalFunctionsEquivFunctionField W.subscheme).1.symm.toMonoidHom r)
    rw [Stacks.Chow.principalDivisorPushforward_eq] at h
    simpa using h⟩

end MMP.Chow
