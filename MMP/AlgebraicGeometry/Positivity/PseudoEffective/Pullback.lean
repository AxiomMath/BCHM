module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigPullback
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Pseudo-effective divisors pull back to pseudo-effective divisors

Let `π : Y ⟶ X` be a birational morphism of smooth projective varieties over `ℂ` and `D` a
pseudo-effective `ℝ`-divisor on `X`. Then the pull-back of `D` along `π` is pseudo-effective.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.of_isRCartierPullback`: the pull-back of a pseudo-effective
  `ℝ`-divisor along a birational morphism of smooth projective complex varieties is
  pseudo-effective.

## Implementation notes

Varieties are over `ℂ`, so `X` and `Y` live in `Scheme.{0}`, with structure morphisms
`sX : X ⟶ Spec ℂ` and `sY : Y ⟶ Spec ℂ`; that `π` is a morphism over `ℂ` is `π ≫ sX = sY`.
Smoothness is `AlgebraicGeometry.IsSmoothVariety` of the structure morphisms; the instances
`IsLocallyNoetherian`, `CompactSpace` and `IsNormal` follow from it and are assumed because the
divisor predicates are stated under them. Pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along the structure morphism; it contains the projectivity of
`sX`, so projectivity of `X` is not a separate hypothesis, while projectivity of `Y` is
`IsGrothendieckProjective sY`.

The pull-back of an `ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback π D G` ("`G` is a
pull-back of `D` along `π`"), unique by `Flips.IsRCartierPullback.eq`; on the smooth variety `X`
every `ℝ`-divisor is `ℝ`-Cartier, so a pull-back exists. The statement is that any such `G` is
pseudo-effective.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Pseudo-effective divisors pull back to pseudo-effective divisors.** Let `π : Y ⟶ X` be a
birational morphism of smooth projective varieties over `ℂ`, with structure morphisms `sX`, `sY`
and `π ≫ sX = sY`. If `D` is a pseudo-effective `ℝ`-divisor on `X` and `G` is the pull-back
of `D` along `π`, then `G` is pseudo-effective. -/
@[mmp "lem_nak_pseff_pullback"]
public theorem IsPseudoEffectiveOver.of_isRCartierPullback {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sY] [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] (hY : IsGrothendieckProjective sY) {π : Y ⟶ X}
    (hπ : π ≫ sX = sY) (hπb : IsBirationalMorphism π) {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) {G : RDivisor Y} (hG : MMP.Flips.IsRCartierPullback π D G) :
    G.IsPseudoEffectiveOver sY := by
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ sY).toIsIntegral
  haveI : IsDominant π := hπb.isDominant
  refine ⟨hY, fun A hA ε hε => ?_⟩
  have hX : IsGrothendieckProjective sX := hD.1
  haveI : IsProper sY := IsProjective.isProper hY
  obtain ⟨-, -, H, -, -, hH, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hX
  have hHamp : MMP.Flips.IsRelativelyAmple sX (1 • Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hHc : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨GH, hGH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback π hHc
  have hGHc : MMP.Flips.IsCartierCombination GH :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hGH).2
  have hεA : MMP.Flips.IsRelativelyAmple sY (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    refine ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL, ?_⟩
    simp [Finset.smul_sum, mul_smul]
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hYv : MMP.Mori.IsNormalVariety ℂ sY :=
    ⟨(MMP.Mori.isVariety_iff ℂ sY).mpr ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩
  have hZv : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  obtain ⟨δ, hδ, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sY
    (𝟙 (Spec (CommRingCat.of ℂ))) hYv hZv sY (Category.comp_id _) hεA
    (ι := Unit) (fun _ => GH) (fun _ => hGHc)
  have h1 := hamp (fun _ => -(δ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have hlin := MMP.Flips.IsRCartierPullback.smul_add_smul hG hGH 1 (δ / 2)
  have hbigX : ((1 : ℝ) • D + (δ / 2) • Divisor.toRDivisor H).IsBigOver sX := by
    have := hD.2 _ hHamp (δ / 2) (by positivity)
    simpa using this
  have hbigY := IsBigOver.of_isRCartierPullback hY hπ hπb hbigX hlin
  have h2 := hbigY.add_of_isPseudoEffectiveOver
    (isBigOver_of_isRelativelyAmple sY hY h1).isPseudoEffectiveOver
  convert h2 using 1
  rw [neg_smul]
  module

end MMP.Mori.RDivisor
