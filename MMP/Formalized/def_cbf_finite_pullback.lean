module
public import MMP.AlgebraicGeometry.Divisor.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Pull-back of formal sums of prime divisors along finite morphisms

Let `τ : Y₂ ⟶ Y₁` be a finite surjective morphism of normal varieties. A *formal sum*
`G = ∑_{P₁} g_{P₁} P₁` over the prime divisors of `Y₁` is an arbitrary function
`P₁ ↦ g_{P₁}`, with no finiteness condition on its support. For every prime divisor `P₁` of
`Y₁` fix a rational function `u_{P₁} ∈ k(Y₁)` with `ord_{P₁}(u_{P₁}) = 1`. The *pull-back*
`τ^* G` is the formal sum over the prime divisors `P₂` of `Y₂` whose coefficient at `P₂` is
`ord_{P₂}(τ^* u_{P₁}) · g_{P₁}` when `τ(η_{P₂})` is the generic point of a prime divisor `P₁`
of `Y₁`, and `0` otherwise.

## Main definitions

* `Mori.formalSumPullback`: the pull-back `τ^*`, as an additive map from formal sums over the
  prime divisors of `Y₁` to formal sums over the prime divisors of `Y₂`.

## Implementation notes

A formal sum with coefficients in an additive group `R` is a function `Mori.PrimeDivisor Y → R`;
the coefficient `ord_{P₂}(τ^* u_{P₁}) · g_{P₁}` is the `ℤ`-multiple
`ord_{P₂}(τ^* u_{P₁}) • g_{P₁}`. The orders of vanishing are Mathlib's
`AlgebraicGeometry.Scheme.ord`, and `τ^*` on rational functions is
`AlgebraicGeometry.functionFieldMap τ`.

A point of `Y₁` is the generic point of a prime divisor exactly when it has coheight one, and
then the prime divisor is unique (`AlgebraicGeometry.PrimeDivisor.genericPoint_injective`); so
the case distinction is on `Order.coheight (τ η_{P₂}) = 1`, with `P₁` the prime divisor
`AlgebraicGeometry.PrimeDivisor.ofCoheightOne` with generic point `τ η_{P₂}`.

The rational function `u_{P₁}` is chosen with `Classical.epsilon`. On a normal `Y₁` the local
ring `𝒪_{Y₁,P₁}` is a discrete valuation ring, so such a `u_{P₁}` exists, and for finite `τ` the
order `ord_{P₂}(τ^* u_{P₁})` is the ramification index of `P₂` over `P₁`.

The definition needs only that `Y₁`, `Y₂` be locally Noetherian integral schemes (for the orders
of vanishing) and `τ` dominant (for `τ^*` on function fields); it does not assume `τ` finite or
surjective, nor `Y₁`, `Y₂` normal.

## References

* [F. Ambro, *Shokurov's boundary property*, §2](https://arxiv.org/abs/math/0210271)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- The *pull-back* `τ^* G` of a formal sum `G = ∑ g_{P₁} P₁` over the prime divisors of `Y₁`
along `τ : Y₂ ⟶ Y₁`: its coefficient at a prime divisor `P₂` of `Y₂` is
`ord_{P₂}(τ^* u_{P₁}) • g_{P₁}` when `τ(η_{P₂})` is the generic point of a prime divisor `P₁` of
`Y₁`, and `0` otherwise. Here `u_{P₁} ∈ k(Y₁)` is a fixed rational function with
`ord_{P₁}(u_{P₁}) = 1`. -/
@[expose, mmp "def_cbf_finite_pullback"]
public noncomputable def formalSumPullback {R : Type*} [AddCommGroup R] {Y₁ Y₂ : Scheme.{u}}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsIntegral Y₂] [IsLocallyNoetherian Y₂]
    (τ : Y₂ ⟶ Y₁) [IsDominant τ] :
    (PrimeDivisor Y₁ → R) →+ (PrimeDivisor Y₂ → R) where
  toFun G P₂ :=
    if h : Order.coheight (τ P₂.genericPoint) = 1 then
      let P₁ : PrimeDivisor Y₁ := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h
      let u : Y₁.functionField :=
        Classical.epsilon fun u : Y₁.functionField => Y₁.ord u P₁.genericPoint = 1
      Y₂.ord (functionFieldMap τ u) P₂.genericPoint • G P₁
    else 0
  map_zero' := by
    funext P₂
    simp
  map_add' G G' := by
    funext P₂
    simp only [Pi.add_apply]
    split_ifs <;> simp [smul_add]

end MMP.Mori
