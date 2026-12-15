module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.DltFloor.QFactorialComponentsNormal
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyDivisorSurvives
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient

/-!
# Normality of the strict transform of `S` on a log terminal model

Let `X` be a smooth projective complex variety of dimension `n + 1` with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`, let `S` be a prime divisor, `B` an `ℝ`-divisor and
`A₀` a `ℚ`-divisor on `X`, and let `D : NonvanishingPltDatum sX n K S B A₀` be a plt datum for
`(X, S, B, A₀)`, with divisors `A = D.A` and `H = D.H` and constant `α = D.α > 0`. Let `B'` be an
`ℝ`-divisor supported on the components of `B` and `t` a real number with `‖B' - B‖ < α t`, put
`Δ(B', t) = S + A + B' + t H`, and let `ψ : X ⤏ Z` be a log terminal model of `K + Δ(B', t)`. Then
the strict transform `T = ψ_* S` is a prime divisor of `Z` which is normal with its reduced scheme
structure.

The divisor `S` is not contracted by `ψ`, hence `T = ψ_* S` is a prime divisor of `Z`. The pair
`(Z, ψ_* Δ(B', t))` is dlt with `Z` `ℚ`-factorial, and the coefficient of `T` in `ψ_* Δ(B', t)`
equals the coefficient `1` of `S` in `Δ(B', t)`. Hence `T` is a component of `⌊ψ_* Δ(B', t)⌋`, and
every component of the round-down of the boundary of a dlt pair on a `ℚ`-factorial variety is
normal.

## Main results

* `NonvanishingPltDatum.exists_transformDivisor_single_eq_isNormal`: `ψ_* S` is a prime divisor `T`
  of `Z` and `T` is normal.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`, so the morphisms to the base are the structure morphisms. That
`T = ψ_* S` is a prime divisor is the equation
`Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1) = Finsupp.single T 1`, and `T` carries
its reduced closed subscheme structure `T.idealSheaf.subscheme`. The hypotheses on `(B', t)` are
`B'.support ⊆ B.support` and `‖B' - B‖ < α t`, which forces `0 < t` since `α > 0`; no bound `t ≤ 1`
is needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- **The strict transform of `S` on a log terminal model is a normal prime divisor.** Let `D` be a
plt datum for `(X, S, B, A₀)` on a smooth projective complex variety `X` of dimension `n + 1` with
canonical divisor `K`, with divisors `A = D.A`, `H = D.H` and constant `α = D.α`. If `B'` is
supported on the components of `B`, `‖B' - B‖ < α t`, and `ψ : X ⤏ Z` is a log terminal model of
`K + S + A + B' + t H`, then `ψ_* S = T` for a prime divisor `T` of `Z` which is normal with its
reduced structure. -/
@[mmp "lem_bnv_plt_model_floor"]
public theorem exists_transformDivisor_single_eq_isNormal {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ) :
    ∃ T : Mori.PrimeDivisor Z,
      Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1 ∧
        IsNormal T.idealSheaf.subscheme := by
  classical
  have ht : 0 < t := by
    have h0 : 0 ≤ DivisorWithCoeffs.supNorm (B' - B) := by
      unfold DivisorWithCoeffs.supNorm; positivity
    have h1 := lt_of_le_of_lt h0 hB'B
    by_contra hneg
    push Not at hneg
    nlinarith [D.α_pos, mul_nonneg D.α_pos.le (neg_nonneg.2 hneg)]
  have hne := D.transformDivisor_single_ne_zero_of_isLogTerminalModel hB' ht hB'B hψ
  rw [Mori.RationalMap.transformDivisor_single] at hne
  rcases hT : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T
  · rw [hT] at hne
    exact absurd rfl hne
  refine ⟨T, Mori.RationalMap.transformDivisor_single_of_eq_some hT 1, ?_⟩
  haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI := QuasiCompact.compactSpace_of_compactSpace sZ
  have hcoeff := RationalMap.IsBirationalContractionOver.coeff_transformDivisor
    (D.isProjectiveVariety.toIsVariety) (sY := sZ) ⟨inferInstance, inferInstance⟩
    hψ.isNegative.isBirationalContractionOver hT
    (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor)
  have hB'S : B'.coeff S = 0 := by
    by_contra h
    exact h (by
      have : S ∉ B.support := by
        rw [Finsupp.mem_support_iff]; exact not_not.mpr D.coeff_self
      by_contra h2
      exact this (hB' (Finsupp.mem_support_iff.mpr h2)))
  have hAS : D.A.toRDivisor.coeff S = 0 := by
    have h1 : D.A'.coeff S = 0 := by
      by_contra h
      exact (D.ne_and_coeff_eq_zero_of_coeff_A' S h).1 rfl
    rw [D.A_eq]
    simp [QDivisor.coeff_toRDivisor, h1]
  have hHS : D.H.toRDivisor.coeff S = 0 := by
    have h1 : D.H'.coeff S = 0 := by
      by_contra h
      exact (D.ne_and_coeff_eq_zero_of_coeff_H' S h).1 rfl
    rw [D.H_eq]
    simp [QDivisor.coeff_toRDivisor, h1]
  have h1 : (Mori.RationalMap.transformDivisor ψ
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor)).coeff T = 1 := by
    rw [hcoeff]
    have e1 : B' S = 0 := hB'S
    have e2 : D.A.toRDivisor S = 0 := hAS
    have e3 : D.H.toRDivisor S = 0 := hHS
    simp [DivisorWithCoeffs.coeff, e1, e2, e3, Finsupp.single_eq_same]
  have hdlt := hψ.isDivisoriallyLogTerminal
  refine IsDivisoriallyLogTerminal.isNormal_subscheme_of_coeff_roundDown_ne_zero hdlt
    hψ.isQFactorial_target T ?_
  rw [DivisorWithCoeffs.coeff_roundDown, h1]
  simp

end MMP.BCHM.NonvanishingPltDatum
