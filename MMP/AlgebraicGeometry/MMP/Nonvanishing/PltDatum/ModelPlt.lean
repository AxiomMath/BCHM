module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt
public import MMP.AlgebraicGeometry.Singularities.PltNegativeContractionImage
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyNegative
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyLogSmoothPair
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient

/-!
# Push-forwards of nearby plt boundaries to a log terminal model are plt

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K_X`,
and let `D` be a `BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)`, with ample divisors
`A = D.A` and `H = D.H` and constant `α = D.α > 0`. Write `Δ(B', t) = S + A + B' + t H`. Let `B'`
be supported on the components of `B` with `‖B' - B‖ < α t` and `0 < t`, let `ψ : X ⤏ Z` be a log
terminal model of `K_X + Δ(B', t)`, and put `T = ψ_* S`. If `B''` is supported on the components
of `B` with `‖B'' - B‖ < α`, `t'' ∈ [0, 1]`, and `B' - B'' + (t - t'') H` is ample, then
`(Z, ψ_* Δ(B'', t''))` is a purely log terminal pair with `⌊ψ_* Δ(B'', t'')⌋ = T`.

## Main results

* `BCHM.NonvanishingPltDatum.isPurelyLogTerminal_transformDivisor_of_isLogTerminalModel`:
  `(Z, ψ_* Δ(B'', t''))` is plt and `⌊ψ_* Δ(B'', t'')⌋ = ψ_* S`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`, of dimension `n + 1`. The conditions on `(B', t)` are
`B'.support ⊆ B.support` and `supNorm (B' - B) < α t`; the condition `0 < t` follows from
`supNorm (B' - B) < α t` and `α > 0`. The boundary `Δ(B'', t'')` is the divisor
`S + A + B'' + t'' • H`, with `S` written `Finsupp.single S 1`, and `T = ψ_* S` is the integral
divisor `Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1)`.

The plt condition on `Z` is stated for the variety structure and the compact topology on `Z` coming
from the quasi-projectivity of the target `Z` of the log terminal model `ψ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- **Push-forwards of nearby plt boundaries are plt.** Let `D` be a `NonvanishingPltDatum` for
`(X, S, B, A₀)` on a smooth projective complex variety `X` of dimension `n + 1` with canonical
divisor `K`, with `A = D.A`, `H = D.H` and `α = D.α`. Let `B'` be supported on the components of
`B` with `‖B' - B‖ < α t`, and let `ψ : X ⤏ Z` be a log terminal model of `K + S + A + B' + t H`.
If `B''` is supported on the components of `B` with `‖B'' - B‖ < α`, `0 ≤ t'' ≤ 1` and
`B' - B'' + (t - t'') H` is ample, then `(Z, ψ_*(S + A + B'' + t'' H))` is plt and its round-down
is `ψ_* S`. -/
@[mmp "lem_bnv_plt_model_plt"]
public theorem isPurelyLogTerminal_transformDivisor_of_isLogTerminalModel {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {B'' : RDivisor X} {t'' : ℝ} (hB'' : B''.support ⊆ B.support)
    (hB''B : DivisorWithCoeffs.supNorm (B'' - B) < D.α) (ht''₀ : 0 ≤ t'') (ht''₁ : t'' ≤ 1)
    (hP : IsRelativelyAmple sX (B' - B'' + (t - t'') • D.H.toRDivisor)) :
    haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sZ
    IsPurelyLogTerminal sZ (Mori.RationalMap.transformDivisor ψ
        (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor)) ∧
      DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor ψ
          (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor)) =
        Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℤ)) := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  have hYn : Mori.IsNormalVariety ℂ sZ := ⟨inferInstance, inferInstance⟩
  have hneg := isNegative_of_isLogTerminalModel D hψ hP
  obtain ⟨hls, hbd, hrd⟩ := D.isLogSmooth_and_isBoundary_and_roundDown_eq hB'' hB''B ht''₀ ht''₁
  have hplt : IsPurelyLogTerminal sX
      (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor) :=
    IsLogSmooth.isPurelyLogTerminal hls hbd (Or.inr ⟨S, hrd⟩)
  refine ⟨RationalMap.IsNegative.isPurelyLogTerminal_transformDivisor hYn D.isCanonicalDivisor
    hplt hneg, ?_⟩
  have hφbc := hneg.isBirationalContractionOver
  have hXv : Mori.IsVariety ℂ sX := hplt.isNormalVariety.1
  refine Finsupp.ext fun Q => ?_
  obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor ψ P = some Q := by
    by_contra hcon
    exact hφbc.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
  have h1 := RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXv hYn hφbc hPQ
    (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor)
  have h2 := RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXv hYn hφbc hPQ
    (Divisor.toRDivisor (Finsupp.single S (1 : ℤ)))
  rw [transformDivisor_toRDivisor_aux, Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor] at h2
  have h4 := congrArg (fun E : Divisor X => E.coeff P) hrd
  simp only [DivisorWithCoeffs.coeff_roundDown] at h4
  have h5 : (Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℤ))).coeff Q =
      DivisorWithCoeffs.coeff (Finsupp.single S (1 : ℤ)) P := by exact_mod_cast h2
  have h6 : (DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor ψ
      (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor))).coeff Q =
      (Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℤ))).coeff Q := by
    rw [DivisorWithCoeffs.coeff_roundDown, h1, h5]
    exact h4
  exact h6

end MMP.BCHM.NonvanishingPltDatum
