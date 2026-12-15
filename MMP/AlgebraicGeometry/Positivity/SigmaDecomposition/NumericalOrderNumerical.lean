module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Numerical

/-!
# The numerical order of a pseudo-effective divisor is a numerical invariant

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X` and `D, D'` two
`ℝ`-divisors on `X` with `D` pseudo-effective and `D' ≡ D`. Then `σ_E(D') = σ_E(D)`.

## Main results

* `Mori.DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver`: numerically equivalent
  `ℝ`-divisors, one of them pseudo-effective, have the same numerical order along every divisor
  over `X`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances `IsLocallyNoetherian X`,
`CompactSpace X` and `IsNormal X` follow from smoothness and are assumed because the divisor
predicates are stated under them. Pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver` along
`sX`, which contains the projectivity of `sX`. Numerical equivalence `D' ≡ D` is
`Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along `sX`. The numerical order is
`Mori.DivisorOver.sigma`, with values in `[0, +∞]`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- **The numerical order is a numerical invariant of pseudo-effective divisors.** Let `X` be a
smooth projective variety over `ℂ` with structure morphism `sX`, `E` a divisor over `X`, `D` a
pseudo-effective `ℝ`-divisor on `X` and `D'` an `ℝ`-divisor numerically equivalent to `D`. Then
`σ_E(D') = σ_E(D)`. -/
@[mmp "lem_nak_sigma_numerical"]
public theorem sigma_eq_of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D D' : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    E.sigma D' = E.sigma D := by
  unfold sigma
  refine iSup_congr fun A => iSup_congr fun hA => ?_
  have hbig : (D + A).IsBigOver sX := by
    simpa using hD.2 A hA 1 one_pos
  refine asymptoticOrder_eq_of_isWeilNumericallyEquivalentOver E hbig ?_
  have e : D' + A - (D + A) = D' - D := add_sub_add_right_eq_sub D' D A
  unfold Flips.IsWeilNumericallyEquivalentOver at h ⊢
  rw [e]
  exact h

end MMP.Mori.DivisorOver
