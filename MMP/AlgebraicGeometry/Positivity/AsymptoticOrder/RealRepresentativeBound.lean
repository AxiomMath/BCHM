module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Numerical
public import MMP.AlgebraicGeometry.Intersection.RLinearEquivalenceNumerical

/-!
# Real representatives bound the asymptotic order

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X` and `D` a big
`ℝ`-divisor on `X`. The asymptotic order `o_E(D)` is an infimum over the effective `ℝ`-divisors
`ℚ`-linearly equivalent to `D`; it is nevertheless bounded by the order of any effective
`ℝ`-divisor `D' ∼_ℝ D`: `o_E(D) ≤ ord_E(D')`.

## Main results

* `DivisorOver.asymptoticOrder_le_ord_of_rLinearlyEquivalent`: if `D` is big, `D' ≥ 0` and
  `D' ∼_ℝ D`, then `o_E(D) ≤ ord_E(D')`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`. Smoothness of `X` is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec ℂ`; the instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` are assumed explicitly. Bigness is
`RDivisor.IsBigOver` along `sX`, which contains the projectivity of `sX`. The asymptotic order
lies in `[0, +∞]`, so the real number `ord_E(D')`, nonnegative since `D' ≥ 0`, enters
through `ENNReal.ofReal`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- **Real representatives bound the asymptotic order.** Let `X` be a smooth projective variety
over `ℂ`, `E` a divisor over `X`, `D` a big `ℝ`-divisor on `X` and `D' ≥ 0` an `ℝ`-divisor with
`D' ∼_ℝ D`. Then `o_E(D) ≤ ord_E(D')`. -/
@[mmp "lem_nak_order_real_representative"]
public theorem asymptoticOrder_le_ord_of_rLinearlyEquivalent {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D D' : RDivisor X} (hD : D.IsBigOver sX)
    (hD' : 0 ≤ D') (h : D'.RLinearlyEquivalent D) :
    E.asymptoticOrder D ≤ ENNReal.ofReal (E.ord D') := by
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  have hnum : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D :=
    RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver sX sX h
  rw [← asymptoticOrder_eq_of_isWeilNumericallyEquivalentOver E hD hnum]
  refine iInf₂_le D' ⟨hD', 0, Fin.elim0, Fin.elim0, ?_⟩
  simp

end MMP.Mori.DivisorOver

end
