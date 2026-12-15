module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalTransfer

/-!
# Log terminal models of numerically equivalent pairs

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective complex varieties,
`φ : X ⤏ Y` a rational map to a normal variety `Y` with `π_Y : Y ⟶ U`, and `(X, Δ)`, `(X, Δ')`
klt pairs. If `K_X + Δ ≡_U μ (K_X + Δ')` for some `μ > 0`, then `φ` is a log terminal model of
`K_X + Δ` over `U` if and only if it is a log terminal model of `K_X + Δ'` over `U`.

## Main results

* `RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver`: for klt pairs
  `(X, Δ)`, `(X, Δ')` with `K_X + Δ ≡_U μ (K_X + Δ')`, `μ > 0`, the log terminal models of
  `K_X + Δ` and of `K_X + Δ'` over `U` coincide.

## Implementation notes

The varieties `X`, `Y`, `U` are schemes over `Spec ℂ` through structure morphisms `s_X`, `s_Y`,
`s_U`, and `π`, `π_Y` are morphisms over `ℂ`. The canonical divisor `K` of the `n`-dimensional
variety `X` is an explicit argument, the same for `(X, Δ)` and `(X, Δ')`. The klt condition is
`Flips.IsKawamataLogTerminal`, which includes that `Δ` and `Δ'` are boundaries, hence effective,
and that `X` is a normal variety.

The conditions that `φ` is a birational contraction over `U`, that `π` and `π_Y` are projective,
and that `Y` is quasi-projective are fields of `RationalMap.IsLogTerminalModel` (through
`RationalMap.IsNegative`). They are therefore contained in the conditions that `φ` is a log
terminal model of `K_X + Δ` and of `K_X + Δ'` over `U`, rather than separate hypotheses. The
normality of `Y` is the instance `IsNormal Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.9
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- A real multiple of a numerically trivial divisor is numerically trivial. -/
private theorem isNumericallyTrivialOver_smul_aux {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] {g : X ⟶ Y}
    {D : RDivisor X} (hD : IsNumericallyTrivialOver k sX g D) (a : ℝ) :
    IsNumericallyTrivialOver k sX g (a • D) := by
  obtain ⟨m, r, L, hL, hDL⟩ := hD.1
  simp_rw [← MMP.Flips.toRDivisor_eq_mapCoeffs] at hDL
  refine ⟨⟨m, a • r, L, hL, ?_⟩, hD.2.1, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  · simp_rw [← MMP.Flips.toRDivisor_eq_mapCoeffs]
    rw [hDL, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_smul, smul_eq_mul]
  · have e := isRIntersectionNumber_sum_mul_degreeOn D r L hL hDL C
    have h0 := isRIntersectionNumber_zero (k := k) (sX := sX) C
    have hx := hD.2.2 C hC _ _ _ _ _ _ _ _ e h0
    have hs := (IsRIntersectionNumber.eq_and_linear k sX C).2 D 0 r L Fin.elim0 Fin.elim0 _ _ a 0
      e h0
    rw [zero_smul, add_zero] at hs
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ h₁ hs]
    have h2 := (IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ h₂ h0
    rw [h2, hx]
    ring

end Aux

/-- **Log terminal models of numerically equivalent pairs** (BCHM Lemma 3.6.9). Let
`π : X ⟶ U` be a morphism of normal quasi-projective complex varieties, `(X, Δ)` and `(X, Δ')`
klt pairs (with the same canonical divisor `K`) and `μ > 0` with `K + Δ ≡_U μ (K + Δ')`. Then
`φ : X ⤏ Y` is a log terminal model of `K + Δ` over `U` if and only if it is a log terminal model
of `K + Δ'` over `U`. -/
@[mmp "lem_bcv_equiv_models_ii"]
public theorem isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ Δ' : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ) (hΔ' : IsKawamataLogTerminal sX n K Δ')
    {μ : ℝ} (hμ : 0 < μ)
    (hN : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Δ)
      (μ • (Divisor.toRDivisor K + Δ')))
    (φ : X.RationalMap Y) :
    IsLogTerminalModel sX sY π πY n K Δ φ ↔ IsLogTerminalModel sX sY π πY n K Δ' φ := by
  haveI : QuasiCompact sX := hXq.toIsVariety.toQuasiCompact
  refine ⟨fun h => IsLogTerminalModel.of_isWeilNumericallyEquivalentOver_smul hXq hUq hπs hπYs
    h hΔ' hμ hN, fun h => ?_⟩
  refine IsLogTerminalModel.of_isWeilNumericallyEquivalentOver_smul hXq hUq hπs hπYs h hΔ
    (inv_pos.2 hμ) ?_
  have h1 := isNumericallyTrivialOver_smul_aux hN (-μ⁻¹)
  have e : (-μ⁻¹) • (Divisor.toRDivisor K + Δ - μ • (Divisor.toRDivisor K + Δ')) =
      (Divisor.toRDivisor K + Δ') - μ⁻¹ • (Divisor.toRDivisor K + Δ) := by
    simp only [smul_sub, smul_smul, neg_smul, neg_mul, inv_mul_cancel₀ hμ.ne', one_smul]
    abel
  rwa [e] at h1

end MMP.BCHM.RationalMap
