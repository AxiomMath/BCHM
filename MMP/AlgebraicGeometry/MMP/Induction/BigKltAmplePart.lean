module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Singularities.KawamataLogTerminalLogCanonical
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# An ample part of a big klt boundary

Let `U` be a normal projective complex variety, `π : X ⟶ U` a projective morphism from a normal
variety `X`, and `(X, Δ)` a klt pair with `Δ` big over `U`. Then `K_X + Δ` is `ℝ`-linearly
equivalent over `U` to `K_X + A + B`, where `A` is an effective `π`-ample `ℚ`-Cartier
`ℚ`-divisor, `B ≥ 0`, the pair `(X, A + B)` is klt and `A + B` is big over `U`; moreover every
log terminal model of `K_X + A + B` over `U` is a log terminal model of `K_X + Δ` over `U`.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isRelativelyAmple_add_of_isBigOver`: a klt pair `(X, Δ)` with
  `Δ` big over `U` is `ℝ`-linearly equivalent over `U` to a klt pair `(X, A + B)` with `A` an
  effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `B ≥ 0` and `A + B` big over `U`, and if
  `K_X + A + B` has a log terminal model over `U`, then so does `K_X + Δ`.

## Implementation notes

Varieties are over `ℂ` in `Scheme.{0}`, `π` is a morphism over `ℂ`, and the pairs `(X, Δ)` and
`(X, A + B)` share an explicit canonical divisor `K` of `X` of dimension `n`. Normality of `X` and
the `ℝ`-Cartier property of `K + Δ` are part of `Flips.IsKawamataLogTerminal`, and the projectivity
of `π` is part of `Mori.RDivisor.IsBigOver`. A log terminal model over `U` is given by a normal
variety `Y`, a morphism `π_Y : Y ⟶ U` over `ℂ` and a rational map `φ : X ⤏ Y` satisfying
`BCHM.RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsKawamataLogTerminal

open MMP.Mori MMP.BCHM

private theorem rLE_refl {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (π : X ⟶ U) (A : RDivisor X) : RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem rLE_symm {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- **An ample part of a big klt boundary.** Let `π : X ⟶ U` be a morphism over `ℂ` from a normal
variety to a normal projective variety, `K` a canonical divisor of `X` of dimension `n`, and
`(X, Δ)` a klt pair with `Δ` big over `U`. Then there are an effective `π`-ample `ℚ`-Cartier
`ℚ`-divisor `A` and an `ℝ`-divisor `B ≥ 0` such that `(X, A + B)` is klt, `A + B` is big over `U`,
`K + A + B ∼_{ℝ,U} K + Δ`, and if `K + A + B` has a log terminal model over `U`, then so does
`K + Δ`. -/
@[mmp "lem_bsl_b_to_c_ample_part"]
public theorem exists_isRelativelyAmple_add_of_isBigOver
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hΔbig : Δ.IsBigOver π) :
    ∃ (A : QDivisor X) (B : RDivisor X), A.IsEffective ∧ A.IsQCartier ∧
      IsRelativelyAmple π (QDivisor.toRDivisor A) ∧ 0 ≤ B ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor A + B) ∧
      (QDivisor.toRDivisor A + B).IsBigOver π ∧
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).RLinearlyEquivalentOver π
        (Divisor.toRDivisor K + Δ) ∧
      ((∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
          (πY : Y ⟶ U) (φ : X.RationalMap Y),
          πY ≫ sU = sY ∧
            RationalMap.IsLogTerminalModel sX sY π πY n K (QDivisor.toRDivisor A + B) φ) →
        ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
          (πY : Y ⟶ U) (φ : X.RationalMap Y),
          πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ) := by
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    IsProjectiveVariety.of_isProjective hU hΔbig.1 hπ
  haveI : IsDominant π := hΔbig.2.1
  have hlc : IsLogCanonical sX n K (Δ + 0) := by
    rw [add_zero]
    exact hΔ.isLogCanonical
  have hnk : ∀ Z : Set X, IsNonKltCentre sX (Δ + 0) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π Δ : Set X) := by
    intro Z hZ
    exfalso
    rw [add_zero] at hZ
    obtain ⟨-, F, n', K', b, -, hb, hb0⟩ := hZ
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
      hΔ.2.1 hΔ.2.2.1 hb
    exact absurd (hΔ.2.2.2 F.valuation
      (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
      (not_lt.2 hb0)
  have hΔ0 : 0 ≤ Δ := fun E => (hΔ.1.isBoundary E).1
  obtain ⟨A, B, hAe, hAq, hAamp, hB0, hklt, hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hXp hU hπ hlc
      hΔ0 hΔbig le_rfl hnk hΔ
  rw [add_zero] at hrle
  have hbig : (QDivisor.toRDivisor A + B).IsBigOver π :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hU.toIsVariety π hΔbig.1 hAamp hB0
      (rLE_refl π _)
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  refine ⟨A, B, hAe, hAq, hAamp, hB0, hklt, hbig, hrle, ?_⟩
  rintro ⟨Y, hY1, hY2, sY, πY, φ, hπY, hφ⟩
  refine ⟨Y, hY1, hY2, sY, πY, φ, hπY, ?_⟩
  have hN : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Δ)
      ((1 : ℝ) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))) := by
    rw [one_smul]
    exact (rLE_symm hrle).isWeilNumericallyEquivalentOver
  exact (RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver hXq hUq hπ hπY
    hΔ hklt one_pos hN φ).2 hφ

end MMP.Flips.IsKawamataLogTerminal
