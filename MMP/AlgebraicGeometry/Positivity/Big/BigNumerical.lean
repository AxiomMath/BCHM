module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AmpleNumericallyTrivialTwist
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig

/-!
# Bigness is a numerical property

Let `X` be a smooth projective variety over `ℂ` and `D, D'` two `ℝ`-divisors on `X` with `D`
big and `D' ≡ D`. Then `D'` is big.

## Main results

* `Mori.RDivisor.IsBigOver.of_isWeilNumericallyEquivalentOver`: an `ℝ`-divisor numerically
  equivalent to a big `ℝ`-divisor is big.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism
`sX : X ⟶ Spec ℂ`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from smoothness and are assumed
because the divisor predicates are stated under them. Bigness is `Mori.RDivisor.IsBigOver` along
`sX`, which contains the projectivity of `sX`, so projectivity of `X` is not a separate
hypothesis. Numerical equivalence `D' ≡ D` is `Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ`
along `sX`: the difference `D' - D` is `ℝ`-Cartier and has degree zero on every proper curve of
`X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Bigness is a numerical property.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `D` a big `ℝ`-divisor on `X` and `D'` an `ℝ`-divisor numerically
equivalent to `D`. Then `D'` is big. -/
@[mmp "lem_nak_big_numerical"]
public theorem IsBigOver.of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D D' : RDivisor X} (hD : D.IsBigOver sX)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    D'.IsBigOver sX := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨m, hm, H, -, hH, E, hE, k, q, φ, hq⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : MMP.Flips.IsRelativelyAmple sX ((m : ℝ)⁻¹ • Divisor.toRDivisor H) :=
    ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => H, le_rfl, fun _ => by positivity, fun _ => hH, by simp⟩
  have hP : MMP.Flips.IsWeilNumericallyEquivalentOver ℂ sX sX (D' - D) 0 := by
    simpa only [MMP.Flips.IsWeilNumericallyEquivalentOver, sub_zero] using h
  have hA' := MMP.Flips.IsRelativelyAmple.add_of_isWeilNumericallyEquivalentOver_zero hD.1 hA hP
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1 hA' hE ?_
  refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
  rw [← hq]
  abel

end MMP.Mori.RDivisor
