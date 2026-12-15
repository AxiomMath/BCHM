module
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableFixedDivisor
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# Prime divisors with positive coefficient on a common resolution are stably fixed

Let `π : X ⟶ Z` and `π_Y : Y ⟶ Z` be projective morphisms of normal varieties with `Y`
`ℚ`-factorial, `μ : X ⤏ Y` a birational contraction over `Z` and `(W, p, q)` a common resolution
of `μ`. Let `D` be an `ℝ`-Cartier divisor on `X`, `G` a prime divisor of `X` and `G_W` the prime
divisor of `W` with `p_* G_W = G`. If the coefficient of `G_W` in `p^* D - q^* (μ_* D)` is
positive, then `G` lies in the stable fixed divisor of `D` over `Z`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.mem_stableFixedDivisorOver_of_coeff_pos`:
  if `coeff_{G_W} (p^* D - q^* (μ_* D)) > 0` and `p_* G_W = G`, then `G` is in the stable fixed
  divisor of `D` over `Z`.

## Implementation notes

The pull-backs `p^* D` and `q^* (μ_* D)` are `ℝ`-divisors `Dp`, `Dq` on `W` given with witnesses
`Flips.IsRCartierPullback`; the witness for `Dp` carries the hypothesis that `D` is `ℝ`-Cartier.
The push-forward `p_* G_W = G` is
`Mori.RationalMap.transformPrimeDivisor p.toRationalMap GW = some G`.

In [BCHM] the varieties `X`, `Y` and `Z` are normal and projective over `ℂ`. Here the base field is
arbitrary, `X` is a normal quasi-projective variety, `Y` a `ℚ`-factorial normal variety and `Z` a
separated scheme; the projectivity of `π` and `π_Y` is part of
`BCHM.RationalMap.IsBirationalContractionOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **A prime divisor with positive coefficient on a common resolution is stably fixed.** Let
`π : X ⟶ Z`, `π_Y : Y ⟶ Z` be projective morphisms with `X` a normal quasi-projective variety, `Y`
a `ℚ`-factorial normal variety and `Z` separated, `μ : X ⤏ Y` a birational contraction over `Z`,
`(W, p, q)` a common resolution of `μ`, and `Dp`, `Dq` pull-backs `p^* D`, `q^* (μ_* D)` of an
`ℝ`-Cartier divisor `D` on `X`. If `G_W` is a prime divisor of `W` with `p_* G_W = G` and
`coeff_{G_W} (Dp - Dq) > 0`, then `G` lies in the stable fixed divisor of `D` over `Z`. -/
@[mmp "lem_bfm_positive_coefficient_fixed"]
public theorem IsBirationalContractionOver.mem_stableFixedDivisorOver_of_coeff_pos
    {k : Type u} [Field k] {X Y Z W : Scheme.{u}} [Z.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    {π : X ⟶ Z} {πY : Y ⟶ Z} {μ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hXq : Mori.IsQuasiProjectiveVariety k sX)
    (hY : IsNormalVariety k sY) (hYq : MMP.Fourfold.IsQFactorial sY)
    (hμ : IsBirationalContractionOver π πY μ) (hpq : IsCommonResolution sX sY μ p q)
    {D : RDivisor X} {Dp Dq : RDivisor W} (hDp : IsRCartierPullback p D Dp)
    (hDq : IsRCartierPullback q (Mori.RationalMap.transformDivisor μ D) Dq)
    {G : Mori.PrimeDivisor X} {GW : Mori.PrimeDivisor W}
    (hG : Mori.RationalMap.transformPrimeDivisor p.toRationalMap GW = some G)
    (hpos : 0 < (Dp - Dq).coeff GW) :
    G ∈ RDivisor.stableFixedDivisorOver π D := by
  classical
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW.1
  show G.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D
  refine le_iInf₂ fun C hC => ?_
  obtain ⟨hC0, hlin⟩ := hC
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver
    (k := k) (sX := sX) hlin
  have hN : IsWeilNumericallyEquivalentOver k sX π (C - D) 0 := by
    show IsNumericallyTrivialOver k sX π (C - D - 0)
    rw [sub_zero]; exact hnum
  have hMc : IsCartierCombination (C - D) := hnum.1
  have hMYc : IsCartierCombination (Mori.RationalMap.transformDivisor μ (C - D)) :=
    hYq.isCartierCombination _
  obtain ⟨Mp, hMp, -⟩ := existsUnique_isRCartierPullback p hMc
  obtain ⟨Mq, hMq, -⟩ := existsUnique_isRCartierPullback q hMYc
  have hMeq : Mp = Mq :=
    IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial hX hXq hY hμ hpq hN
      hMp hMq
  subst hMeq
  have hCp : IsRCartierPullback p C (Dp + Mp) := by
    have := hDp.smul_add_smul hMp 1 1
    simpa using this
  have hCq : IsRCartierPullback q (Mori.RationalMap.transformDivisor μ C) (Dq + Mp) := by
    have := hDq.smul_add_smul hMq 1 1
    rwa [one_smul, one_smul, one_smul, one_smul, ← map_add, add_sub_cancel] at this
  have hCp0 : 0 ≤ Dp + Mp :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback p hCp.isRCartier hC0).2 _ hCp
  have hμC0 : 0 ≤ Mori.RationalMap.transformDivisor μ C := by
    rw [← IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hμ hpq hCp]
    exact Mori.RationalMap.transformDivisor_nonneg _ hCp0
  have hCq0 : 0 ≤ Dq + Mp :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback q hCq.isRCartier hμC0).2 _ hCq
  have hcoeff := IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hX hW
    hpq.isBirationalMorphism_fst hCp hG
  have hpos' : 0 < C.coeff G := by
    rw [← hcoeff]
    have h2 : 0 ≤ (Dq + Mp) GW := hCq0 GW
    have h1 : 0 < (Dp - Dq) GW := hpos
    simp only [Finsupp.add_apply, Finsupp.sub_apply] at h1 h2 ⊢
    show 0 < Dp GW + Mp GW
    linarith
  exact Finset.le_sup (f := fun E : Mori.PrimeDivisor X => E.idealSheaf.support)
    (Finsupp.mem_support_iff.mpr hpos'.ne')

end MMP.BCHM.RationalMap
