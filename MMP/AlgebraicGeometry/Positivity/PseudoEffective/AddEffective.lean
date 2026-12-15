module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddEffective

/-!
# A pseudo-effective divisor plus an effective divisor is pseudo-effective

Let `X` be a normal projective variety over a field `k`, `D` a pseudo-effective `ℝ`-divisor and
`G ≥ 0` an effective `ℝ`-divisor on `X`. Then `D + G` is pseudo-effective: for `A` ample and
`ε > 0`, `D + ε A` is big, hence so is `(D + ε A) + G = (D + G) + ε A`, since a big divisor plus
an effective divisor is big (`RDivisor.IsBigOver.add_of_nonneg`).

## Main results

* `RDivisor.IsPseudoEffectiveOver.add_of_nonneg`: adding an effective `ℝ`-divisor to a
  pseudo-effective `ℝ`-divisor gives a pseudo-effective `ℝ`-divisor.

## Implementation notes

Birkar, Cascini, Hacon and McKernan work over `ℂ`; here `k` is an arbitrary field. A normal
variety `X` over `k` is an integral, locally Noetherian, quasi-compact normal scheme with a
structure morphism `sX : X ⟶ Spec k`. Pseudo-effectivity is `RDivisor.IsPseudoEffectiveOver`
along `sX`, which includes the projectivity of `sX`. Effectivity of `G` is `0 ≤ G`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), no. 2, 405–468, §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **A pseudo-effective divisor plus an effective divisor is pseudo-effective.** Let `X` be a
normal projective variety over a field `k` with structure morphism `sX`, `D` a pseudo-effective
`ℝ`-divisor and `G ≥ 0` an effective `ℝ`-divisor on `X`. Then `D + G` is pseudo-effective. -/
@[mmp "lem_bnv_pseff_add_effective"]
public theorem IsPseudoEffectiveOver.add_of_nonneg {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D G : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (hG : 0 ≤ G) :
    (D + G).IsPseudoEffectiveOver sX := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  have h := (hD.2 A hA ε hε).add_of_nonneg hG
  rwa [add_right_comm] at h

end MMP.Mori.RDivisor
