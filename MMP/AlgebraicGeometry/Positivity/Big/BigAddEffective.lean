module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.EffectivePseudoEffective

/-!
# Big plus effective is big

Let `X` be a normal projective variety over a field `k`, let `D` be a big `ℝ`-divisor on `X` and
let `G ≥ 0` be an effective `ℝ`-divisor on `X`. Then `D + G` is big.

## Main results

* `RDivisor.IsBigOver.add_of_nonneg`: the sum of a big and an effective `ℝ`-divisor is big.

## Implementation notes

A normal variety `X` over `k` is an integral, locally Noetherian, quasi-compact normal scheme with
a structure morphism `sX : X ⟶ Spec k`. Bigness of an `ℝ`-divisor is `RDivisor.IsBigOver` along
`sX`, which includes the projectivity of `sX`. Effectivity of `G` is `0 ≤ G`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*](https://arxiv.org/abs/math/0610203)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Big plus effective is big.** Let `X` be a normal projective variety over a field `k` with
structure morphism `sX`, `D` a big `ℝ`-divisor and `G ≥ 0` an effective `ℝ`-divisor on `X`.
Then `D + G` is big. -/
@[mmp "lem_bnv_big_add_effective"]
public theorem IsBigOver.add_of_nonneg {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D G : RDivisor X} (hD : D.IsBigOver sX) (hG : 0 ≤ G) :
    (D + G).IsBigOver sX := by
  exact hD.add_of_isPseudoEffectiveOver (isPseudoEffectiveOver_of_nonneg sX hD.1 hG)

end MMP.Mori.RDivisor
