module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyAmple
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.LinearEquivalence

/-!
# Bigness of adjoint divisors from a plt non-vanishing datum

Let `X` be a smooth projective complex variety with canonical divisor `K_X`, let `S` be a prime
divisor on `X`, `B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor, and let `D` be a plt non-vanishing datum
`NonvanishingPltDatum` for `(X, S, B, A₀)`. Among its data are an ample `ℚ`-divisor `H`, a constant
`α > 0` and an ample `ℚ`-divisor `A` with `A ∼_ℚ A₀`, and `K_X + S + A₀ + B` is pseudo-effective.
If `B'` is an `ℝ`-divisor whose support is contained in that of `B`, and `t > 0` satisfies
`‖B' - B‖ < α t`, then `K_X + S + A + B' + t H` is big.

Indeed `K_X + S + A + B` is `ℚ`-linearly equivalent to `K_X + S + A₀ + B`, hence pseudo-effective,
and `K_X + S + A + B' + t H = (K_X + S + A + B) + (B' - B + t H)`, where `B' - B + t H` is ample by
`NonvanishingPltDatum.isRelativelyAmple_sub_add_smul`.

## Main results

* `NonvanishingPltDatum.isBigOver_add`: `K_X + S + A + B' + t H` is big whenever
  `Supp B' ⊆ Supp B`, `0 < t` and `‖B' - B‖ < α t`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`, and
bigness is `RDivisor.IsBigOver` along `sX`. The prime divisor `S` is written `Finsupp.single S 1`
and the norm `‖·‖` is `DivisorWithCoeffs.supNorm`. In [BCHM] the parameter `t` ranges over
`(0, 1]`; the bound `t ≤ 1` is not needed for bigness and is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- Let `D` be a plt datum for `(X, S, B, A₀)` on a smooth projective complex variety `X` with
canonical divisor `K`. If `Supp B' ⊆ Supp B`, `0 < t` and `‖B' - B‖ < D.α * t`, then
`K + S + D.A + B' + t • D.H` is big. -/
@[mmp "lem_bnv_plt_family_big"]
public theorem isBigOver_add {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X}
    {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht : 0 < t)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t) :
    (Divisor.toRDivisor K +
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor)).IsBigOver sX := by
  have hlin : (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B).RLinearlyEquivalent
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) := by
    obtain ⟨k, q, φ, h⟩ := D.qLinearlyEquivalent
    refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
    rw [← h]; abel
  have hpe := RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent D.isPseudoEffectiveOver hlin
  have h := hpe.2 _ (D.isRelativelyAmple_sub_add_smul hB' ht hB'B) 1 one_pos
  convert h using 1
  module

end MMP.BCHM.NonvanishingPltDatum
