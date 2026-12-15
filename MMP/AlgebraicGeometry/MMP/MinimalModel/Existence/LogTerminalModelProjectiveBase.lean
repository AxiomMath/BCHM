module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToFAllDimensions
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.BigAdjointKltBoundary
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.BigOverPseudoEffective
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# Log terminal models over a projective base

Let `π : X ⟶ U` be a morphism of normal projective complex varieties and `(X, Δ)` a klt pair such
that either `Δ` is big over `U` and `K_X + Δ` is pseudo-effective over `U`, or `K_X + Δ` is big
over `U`. Then `K_X + Δ` has a log terminal model over `U`.

In the first case the nonvanishing theorem (`BCHM.Nonvanishing`) gives `D ≥ 0` with
`K_X + Δ ∼_{ℝ,U} D`, and the existence of log terminal models (`BCHM.ExistenceOfLogTerminalModels`)
gives the log terminal model. In the second case one replaces `Δ` by `Δ' = Δ + ε B`, where `B ≥ 0`
and `K_X + Δ ∼_{ℝ,U} B`, so that `Δ'` is big over `U`, `K_X + Δ'` is big (hence pseudo-effective)
over `U` and `K_X + Δ' ≡_U (1 + ε)(K_X + Δ)`; a log terminal model of `K_X + Δ'` is then one of
`K_X + Δ`.

## Main results

* `BCHM.exists_isLogTerminalModel_of_isBigOver`: under either bigness hypothesis, `K_X + Δ`
  has a log terminal model over `U`.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels`: varieties over `ℂ` in `Scheme.{0}`, the
scheme-theoretic properties of `X` as instances, and `π` a morphism over `ℂ`, `π ≫ s_U = s_X`. The
canonical divisor `K` of `X` is explicit, and the klt condition (`Flips.IsKawamataLogTerminal`)
contains that `(X, Δ)` is a log pair, that `X` is a normal variety and, through
`Mori.Divisor.IsCanonicalDivisor`, that `dim X = n`.

The source assumes that `X` is projective. This is not a hypothesis here: both bigness over `U`
(`Mori.RDivisor.IsBigOver`) and pseudo-effectivity over `U` (`Mori.RDivisor.IsPseudoEffectiveOver`)
contain the projectivity of `π`, and a scheme projective over the projective variety `U` is a
projective variety (`Mori.IsProjectiveVariety.of_isProjective`).

The log terminal model is stated as in `BCHM.ExistenceOfLogTerminalModels`: a normal variety `Y`
with a morphism `π_Y : Y ⟶ U` over `ℂ` and a rational map `φ : X ⤏ Y` with
`BCHM.RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (1)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Helpers

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_symm {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') : RDivisor.RLinearlyEquivalentOver π D' D := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, -r, φ, -s, L, hL, ?_⟩
  rw [← neg_sub, e]
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

private theorem rle_add_right {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (E : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π (D + E) (D' + E) := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [add_sub_add_right_eq_sub]; exact e⟩

private theorem rle_smul {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (t : ℝ) :
    RDivisor.RLinearlyEquivalentOver π (t • D) (t • D') := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, t • r, φ, t • s, L, hL, ?_⟩
  rw [← smul_sub, e]
  simp [Finset.smul_sum, smul_smul, smul_add]

end Helpers

/-- If `(X, Δ)` is klt, `Δ` is big over `U` and `K + Δ` is pseudo-effective over `U`, then, if
Theorems A–F hold in dimension `n` (`BCHM.TheoremsAToF`), `K + Δ` has a log terminal model over
`U`. -/
private theorem exists_ltm_of_isBigOver_of_isPseudoEffectiveOver {n : ℕ} (hT : TheoremsAToF n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hΔbig : Δ.IsBigOver π) (hpseff : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ := by
  obtain ⟨D, hD0, hlin⟩ :=
    hT.nonvanishing U sU hU X sX π hΔbig.1 hπ K Δ hklt hΔbig hpseff
  exact hT.existenceOfLogTerminalModels U sU hU X sX π hπ K Δ hklt hΔbig D
    (DivisorWithCoeffs.isEffective_iff_nonneg.2 hD0) hlin

/-- **Log terminal models over a projective base** (BCHM Theorem 1.2 (1)). Let `U` be a normal
projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X` of
dimension `n` and `(X, Δ)` a klt pair such that either `Δ` is big over `U` and `K + Δ` is
pseudo-effective over `U`, or `K + Δ` is big over `U`. Then `K + Δ` has a log terminal model
`φ : X ⤏ Y` over `U`. -/
@[mmp "lem_bmn_proj_ltm"]
public theorem exists_isLogTerminalModel_of_isBigOver {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ := by
  classical
  have hT := theoremsAToF n
  rcases hbig with ⟨hΔbig, hpseff⟩ | hbig
  · exact exists_ltm_of_isBigOver_of_isPseudoEffectiveOver hT hU hπ hklt hΔbig hpseff
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sU := hU
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hXproj : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hbig.1 hπ
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hXproj
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hklt.1.isNormalVariety.1
  haveI : IsDominant π := hbig.2.1
  obtain ⟨ε, hε, B, hB0, -, hrle, hklt', hbig'⟩ :=
    IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_smul_isBigOver hUq hπ hklt hbig
  obtain ⟨A, -, hAamp, B₁, hB₁, hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg hXv hUq hπ hbig
  set D : RDivisor X := Divisor.toRDivisor K + Δ with hD
  have hD' : Divisor.toRDivisor K + (Δ + ε • B) = D + ε • B := by rw [hD]; abel
  have hbigD' : (Divisor.toRDivisor K + (Δ + ε • B)).IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hbig.1
      (A := QDivisor.toRDivisor A) (B := B₁ + ε • B) hAamp
      (add_nonneg hB₁ (smul_nonneg hε.le hB0)) ?_
    rw [hD', ← add_assoc]
    exact rle_add_right hlin _
  have hpseff' : (Divisor.toRDivisor K + (Δ + ε • B)).IsPseudoEffectiveOver π :=
    RDivisor.IsBigOver.isPseudoEffectiveOver_of_isQuasiProjectiveVariety hUq hbigD'
  obtain ⟨Y, hYn, hYnorm, sY, πY, φ, hπY, hφ⟩ :=
    exists_ltm_of_isBigOver_of_isPseudoEffectiveOver hT hU hπ hklt' hbig' hpseff'
  haveI := hYn
  haveI := hYnorm
  have hμ : 0 < ((1 : ℝ) + ε)⁻¹ := inv_pos.2 (by linarith)
  have h1 : RDivisor.RLinearlyEquivalentOver π (ε • B + D) (ε • D + D) :=
    rle_add_right (rle_smul (rle_symm hrle) ε) D
  have h2 : RDivisor.RLinearlyEquivalentOver π (((1 : ℝ) + ε)⁻¹ • (D + ε • B)) D := by
    have h3 := rle_smul h1 (((1 : ℝ) + ε)⁻¹)
    have e1 : D + ε • B = ε • B + D := add_comm _ _
    have e2 : ((1 : ℝ) + ε)⁻¹ • (ε • D + D) = D := by
      have : ((1 : ℝ) + ε)⁻¹ • (ε • D + D) = (((1 : ℝ) + ε)⁻¹ * (1 + ε)) • D := by module
      rw [this, inv_mul_cancel₀ (by linarith), one_smul]
    rw [e1]
    rw [e2] at h3
    exact h3
  have hN : IsWeilNumericallyEquivalentOver ℂ sX π D
      (((1 : ℝ) + ε)⁻¹ • (Divisor.toRDivisor K + (Δ + ε • B))) := by
    rw [hD']
    exact RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (rle_symm h2)
  refine ⟨Y, hYn, hYnorm, sY, πY, φ, hπY, ?_⟩
  exact (RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver hXq hUq hπ hπY
    hklt hklt' hμ hN φ).2 hφ

end MMP.BCHM
