module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyLogSmoothPair
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyBig

/-!
# Existence of log terminal models for nonvanishing plt data

Let `n` be a natural number and `X` a smooth projective complex variety of dimension `n + 1`, with
structure morphism `sX : X ⟶ Spec ℂ` and canonical divisor `K`, let `S` be a prime divisor, `B` an
`ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`, and let `D : BCHM.NonvanishingPltDatum sX n K S B A₀`,
with ample `ℚ`-divisors `D.A` and `D.H` and constant `0 < D.α ≤ 1`. If log terminal models exist
in dimension `n + 1` (`BCHM.ExistenceOfLogTerminalModels`), then for every `ℝ`-divisor `B'` with
`Supp B' ⊆ Supp B` and every real `t` with `0 < t ≤ 1` and `‖B' - B‖ < D.α * t`, where `‖·‖` is the
sup norm of coefficients, the divisor `K + S + D.A + B' + t D.H` has a log terminal model over
`Spec ℂ`.

## Main results

* `BCHM.NonvanishingPltDatum.exists_isLogTerminalModel`: `K + S + D.A + B' + t D.H` has a log
  terminal model over `Spec ℂ` whenever `Supp B' ⊆ Supp B`, `0 < t ≤ 1` and `‖B' - B‖ < D.α * t`.

## Implementation notes

Varieties are complex varieties: schemes `X : Scheme.{0}` with a structure morphism
`sX : X ⟶ Spec ℂ`. Since `X` has dimension `n + 1`, existence of log terminal models is assumed
in dimension `n + 1`. The conditions on `B'` and `t` are stated as `B'.support ⊆ B.support`,
`0 < t`, `t ≤ 1` and `Mori.DivisorWithCoeffs.supNorm (B' - B) < D.α * t`, and the divisor
`S + D.A + B' + t D.H` is written `Finsupp.single S 1 + D.A + B' + t • D.H`. A log terminal model
over `Spec ℂ` is a rational map `ψ : X ⤏ Z` to a normal locally Noetherian scheme `Z` with
structure morphism `sZ : Z ⟶ Spec ℂ`, satisfying `BCHM.RationalMap.IsLogTerminalModel` with base
`Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- Assume the existence of log terminal models in dimension `n + 1`, and let
`D : NonvanishingPltDatum sX n K S B A₀`, where `X` is a smooth projective complex variety of
dimension `n + 1` with structure morphism `sX` and canonical divisor `K`, `S` is a prime divisor,
`B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`. If `Supp B' ⊆ Supp B`, `0 < t ≤ 1` and
`‖B' - B‖ < D.α * t` in the sup norm, then `K + S + D.A + B' + t D.H` has a log terminal model
`ψ : X ⤏ Z` over `Spec ℂ`. -/
@[mmp "lem_bnv_plt_family_ltm"]
public theorem exists_isLogTerminalModel {n : ℕ} (hC : ExistenceOfLogTerminalModels (n + 1))
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {K : Divisor X}
    {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t) :
    ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (sZ : Z ⟶ Spec (.of ℂ))
      (ψ : X.RationalMap Z), RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
        (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ := by
  classical
  haveI : IsIntegral X := (inferInstance : IsSmoothVariety ℂ sX).toIsIntegral
  haveI : LocallyOfFiniteType sX := (inferInstance : IsSmoothVariety ℂ sX).toLocallyOfFiniteType
  have hα : D.α * t ≤ D.α := by nlinarith [D.α_pos]
  have hB'B' : DivisorWithCoeffs.supNorm (B' - B) < D.α := lt_of_lt_of_le hB'B hα
  obtain ⟨hΔ, hΔb, hrd⟩ := D.isLogSmooth_and_isBoundary_and_roundDown_eq hB' hB'B' ht.le ht₁
  have hA : ∀ P, D.A.toRDivisor P = (D.a : ℝ)⁻¹ * (D.A' P : ℝ) := fun P => by
    rw [D.A_eq]
    show (((D.a : ℚ)⁻¹ * (D.A' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  have hH : ∀ P, D.H.toRDivisor P = (D.h : ℝ)⁻¹ * (D.H' P : ℝ) := fun P => by
    rw [D.H_eq]
    show (((D.h : ℚ)⁻¹ * (D.H' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  have hB'0 : ∀ P, B P = 0 → B' P = 0 := fun P h => by
    by_contra h'
    exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h'))) h
  have hB'S : B' S = 0 := hB'0 S D.coeff_self
  have hA0 : (0 : QDivisor X) ≤ D.A := by
    intro P
    rw [D.A_eq]
    show (0 : ℚ) ≤ (D.a : ℚ)⁻¹ * (D.A' P : ℚ)
    have h1 : (0 : ℚ) ≤ (D.a : ℚ)⁻¹ := by positivity
    have h2 : (0 : ℚ) ≤ (D.A' P : ℚ) := by
      rcases D.coeff_A' P with h | h
      · have : D.A' P = 0 := h
        rw [this]; simp
      · have : D.A' P = 1 := h
        rw [this]; simp
    positivity
  have hBn : (0 : RDivisor X) ≤ B' + t • D.H.toRDivisor := by
    intro P
    have hΔP := (hΔb P).1
    have hc : ((Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor : RDivisor X)) P =
        (Finsupp.single S (1 : ℝ) : RDivisor X) P + (D.a : ℝ)⁻¹ * (D.A' P : ℝ) + B' P +
          t * ((D.h : ℝ)⁻¹ * (D.H' P : ℝ)) := by
      rw [← hA, ← hH]; simp
    have hc' : (B' + t • D.H.toRDivisor) P = B' P + t * ((D.h : ℝ)⁻¹ * (D.H' P : ℝ)) := by
      rw [← hH]; simp
    show (0 : ℝ) ≤ (B' + t • D.H.toRDivisor) P
    rw [hc']
    simp only [DivisorWithCoeffs.coeff_apply] at hΔP
    by_cases hPS : P = S
    · subst hPS
      have h2 : D.H' P = 0 := by
        by_contra h
        exact (D.ne_and_coeff_eq_zero_of_coeff_H' P h).1 rfl
      rw [hB'S, h2]; simp
    · by_cases h1 : D.A' P = 0
      · rw [hc, h1, Finsupp.single_eq_of_ne' (Ne.symm hPS)] at hΔP
        simpa using hΔP
      · obtain ⟨-, hb, hH0⟩ := D.ne_and_coeff_eq_zero_of_coeff_A' P h1
        have hH00 : D.H' P = 0 := hH0
        rw [hB'0 P hb, hH00]; simp
  have hAn : IsRelativelyAmple sX D.A.toRDivisor := D.isRelativelyAmple_A
  exact ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isLogSmooth hC
    D.isProjectiveVariety D.isCanonicalDivisor S D.A (B' + t • D.H.toRDivisor) (by abel)
    hΔ hΔb hrd hA0 hAn hBn (D.isBigOver_add hB' ht hB'B)

end MMP.BCHM.NonvanishingPltDatum
