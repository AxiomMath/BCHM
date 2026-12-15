module
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen

/-!
# The order of an effective divisor along a divisor over a variety is nonnegative

Let `X` be a normal variety, `(Y, f, E)` a divisor over `X` and `D ≥ 0` an effective `ℝ`-Cartier
divisor on `X`. Then the order `ord_E(D) = coeff_E(f^*D)` is nonnegative: the pull-back of an
effective `ℝ`-Cartier divisor along the dominant morphism `f` is effective.

## Main results

* `Mori.DivisorOver.ord_nonneg`: `0 ≤ ord_E(D)` for every effective `ℝ`-divisor `D`.

## Implementation notes

The order `Mori.DivisorOver.ord` is `0` by convention when `D` has no pull-back along `f`, which
is the case whenever `D` is not `ℝ`-Cartier. The inequality therefore holds for every effective
`ℝ`-divisor `D`, and `Mori.DivisorOver.ord_nonneg` assumes no `ℝ`-Cartier hypothesis on `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- **The order of an effective divisor is nonnegative.** If `D ≥ 0` is an effective
`ℝ`-divisor on a normal integral scheme `X` and `(Y, f, E)` is a divisor over `X`, then
`0 ≤ ord_E(D)`. -/
@[mmp "lem_nak_order_nonneg"]
public theorem ord_nonneg (E : DivisorOver k sX) {D : RDivisor X} (hD : 0 ≤ D) :
    0 ≤ E.ord D := by
  classical
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  haveI := E.isDominant
  haveI : CompactSpace E.Y :=
    haveI := E.isNormalVariety.1.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  unfold ord
  split_ifs with h
  · refine MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage h.choose_spec (O := ⊤)
      (fun P _ => ?_) E.E ?_
    · exact hD P
    · refine ⟨E.E.genericPoint, ?_, trivial⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
  · exact le_rfl

end MMP.Mori.DivisorOver
