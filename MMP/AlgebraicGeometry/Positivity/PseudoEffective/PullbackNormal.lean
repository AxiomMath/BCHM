module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddAmple
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Pseudo-effective divisors pull back to pseudo-effective divisors on normal varieties

Let `f : Y ⟶ X` be a birational morphism of normal projective varieties over a field `k` and `D`
a pseudo-effective `ℝ`-Cartier divisor on `X`. The pull-back `f^* D` of `D` along `f` is
pseudo-effective.

Given an ample `ℝ`-Cartier divisor `A_Y` on `Y` and `ε > 0`, choose an ample Cartier divisor `H`
on `X` and `δ > 0` with `A_Y - δ f^* H` ample. The divisor `D + ε δ H` is big, the divisor
`f^* D + ε δ f^* H` is big, and `f^* D + ε A_Y = (f^* D + ε δ f^* H) + ε (A_Y - δ f^* H)` is big as
the sum of a big and an ample divisor.

## Main results

* `RDivisor.isPseudoEffectiveOver_of_isRCartierPullback`: the pull-back of a pseudo-effective
  `ℝ`-Cartier divisor along a birational morphism of normal projective varieties is
  pseudo-effective.

## Implementation notes

Bigness and ampleness of `D + ε δ H`, `f^* D + ε δ f^* H` and `A_Y - δ f^* H` need no hypothesis
on the base field, so `isPseudoEffectiveOver_of_isRCartierPullback` is stated over an arbitrary
field `k` rather than over `ℂ`. The varieties `X` and `Y` are integral, locally Noetherian,
quasi-compact normal schemes with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k`; that
`f` is a morphism over `k` is `f ≫ sX = sY`. Pseudo-effectivity of `D` is
`Mori.RDivisor.IsPseudoEffectiveOver D sX`, which contains the projectivity of `sX`, so
projectivity of `X` is not a separate hypothesis, while projectivity of `Y` is
`IsGrothendieckProjective sY`.

The pull-back of an `ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback f D G` ("`G` is a
pull-back of `D` along `f`"), unique by `Flips.IsRCartierPullback.eq`. The relation
`Flips.IsRCartierPullback f D G` contains a presentation of `D` as a real combination of Cartier
divisors, so `D` being `ℝ`-Cartier is not stated separately, and pseudo-effectivity of `G` is
asserted for every `G` with `Flips.IsRCartierPullback f D G`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), no. 2, 405–468.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Pseudo-effective divisors pull back to pseudo-effective divisors.** Let `f : Y ⟶ X` be a
birational morphism of normal projective varieties over a field `k`, with structure morphisms
`sX`, `sY` and `f ≫ sX = sY`. If `D` is a pseudo-effective `ℝ`-Cartier divisor on `X` and `G` is
the pull-back `f^* D`, then `G` is pseudo-effective. -/
@[mmp "lem_bnv_pullback_pseff"]
public theorem isPseudoEffectiveOver_of_isRCartierPullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (hY : IsGrothendieckProjective sY)
    {f : Y ⟶ X} (hf : f ≫ sX = sY) (hfb : IsBirationalMorphism f)
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) {G : RDivisor Y}
    (hG : MMP.Flips.IsRCartierPullback f D G) :
    G.IsPseudoEffectiveOver sY := by
  classical
  haveI : IsDominant f := hfb.isDominant
  refine ⟨hY, fun A hA ε hε => ?_⟩
  have hX : IsGrothendieckProjective sX := hD.1
  haveI : IsProper sY := IsProjective.isProper hY
  haveI : IsProper sX := IsProjective.isProper hX
  haveI : IsSeparated sX := inferInstance
  haveI : LocallyOfFiniteType sX := inferInstance
  have hfp : IsGrothendieckProjective f :=
    AlgebraicGeometry.IsProjective.of_comp f sX (hf ▸ hY)
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hX
  haveI := hL
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  have hH : MMP.Flips.IsRelativelyAmpleCartier sX H := by
    haveI := hHc.isInvertibleModule_divisorialSheaf
    refine ⟨hHc, fun U hU => ?_⟩
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback (sX ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
      (hrel.isAmple_preimage sX L U hU)
  have hHamp : MMP.Flips.IsRelativelyAmple sX (1 • Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hHc' : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨GH, hGH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback f hHc'
  have hGHc : MMP.Flips.IsCartierCombination GH :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hGH).2
  have hεA : MMP.Flips.IsRelativelyAmple sY (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    refine ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL, ?_⟩
    simp [Finset.smul_sum, mul_smul]
  haveI : IsNormal (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed k
  have hYv : MMP.Mori.IsNormalVariety k sY :=
    ⟨(MMP.Mori.isVariety_iff k sY).mpr ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩
  have hZv : MMP.Mori.IsNormalVariety k (𝟙 (Spec (CommRingCat.of k))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  obtain ⟨δ, hδ, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul k sY
    (𝟙 (Spec (CommRingCat.of k))) hYv hZv sY (Category.comp_id _) hεA
    (ι := Unit) (fun _ => GH) (fun _ => hGHc)
  have h1 := hamp (fun _ => -(δ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have hlin := MMP.Flips.IsRCartierPullback.smul_add_smul hG hGH 1 (δ / 2)
  have hbigX : ((1 : ℝ) • D + (δ / 2) • Divisor.toRDivisor H).IsBigOver sX := by
    have := hD.2 _ hHamp (δ / 2) (by positivity)
    simpa using this
  have hbigY : ((1 : ℝ) • G + (δ / 2) • GH).IsBigOver sY := by
    have := IsBigOver.comp_of_isRCartierPullback (k := k) (sX := sX)
      (U := Spec (CommRingCat.of k)) hfp hfb hbigX hlin
    rwa [hf] at this
  have h2 := hbigY.add_of_isRelativelyAmple h1
  convert h2 using 1
  rw [neg_smul]
  module

end MMP.Mori.RDivisor
