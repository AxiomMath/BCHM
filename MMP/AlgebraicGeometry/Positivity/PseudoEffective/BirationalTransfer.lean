module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.PullbackNormal
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.AddEffective
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.LinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# Transfer of pseudo-effectivity to a birational model

For a birational morphism `f : Y ⟶ X` of normal projective varieties over `ℂ`, an `ℝ`-divisor on
`Y` that is `ℝ`-linearly equivalent to the pull-back of a pseudo-effective `ℝ`-Cartier divisor on
`X` plus an effective `ℝ`-divisor is pseudo-effective. In particular, if `(X, Δ)` is a log pair
with `K_X + Δ` pseudo-effective and `K_Y + Θ ∼_ℝ f^*(K_X + Δ) + G` with `G ≥ 0`, then `K_Y + Θ`
is pseudo-effective.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent_pullback_add`: if `D` is a
  pseudo-effective `ℝ`-divisor on `X` with pull-back `P = f^*D` along a birational morphism
  `f : Y ⟶ X`, and `D' ∼_ℝ P + G` with `G ≥ 0`, then `D'` is pseudo-effective.

## Implementation notes

The theorem is stated for an arbitrary pseudo-effective `ℝ`-divisor `D` on `X` and an arbitrary
`ℝ`-divisor `D'` on `Y`; taking `D = K_X + Δ` and `D' = K_Y + Θ` gives the statement for a log pair
`(X, Δ)`. The only property of `D` used besides pseudo-effectivity is that it is `ℝ`-Cartier, so
that its pull-back `P = f^*D` exists. This is expressed by `Flips.IsRCartierPullback f D P`,
whose datum contains a presentation of `D` as a real combination of Cartier divisors.

Pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver` along the structure morphisms
`X ⟶ Spec ℂ` and `Y ⟶ Spec ℂ`, and includes projectivity of the structure morphism of `X`.
Projectivity of the structure morphism of `Y`, compatibility of `f` with the structure morphisms,
normality, irreducibility, local Noetherianity and quasi-compactness make `X` and `Y` normal
projective varieties. The schemes live in `Scheme.{0}`, since the base is `Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Transfer of pseudo-effectivity to a birational model.** Let `f : Y ⟶ X` be a birational
morphism over `ℂ` of normal projective varieties, `D` a pseudo-effective `ℝ`-divisor on `X` with
pull-back `P = f^*D`, and `D', G` `ℝ`-divisors on `Y` with `G ≥ 0` and `D' ∼_ℝ P + G`. Then `D'`
is pseudo-effective. For `D = K_X + Δ` with `(X, Δ)` a log pair and `D' = K_Y + Θ`, this says that
`K_Y + Θ ∼_ℝ f^*(K_X + Δ) + G` is pseudo-effective when `K_X + Δ` is. -/
@[mmp "lem_bnv_pseff_transfer"]
public theorem IsPseudoEffectiveOver.of_rLinearlyEquivalent_pullback_add
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] [IrreducibleSpace Y]
    (hY : IsGrothendieckProjective sY) {f : Y ⟶ X} (hfb : IsBirationalMorphism f)
    (hf : f ≫ sX = sY) {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback f D P) {G : RDivisor Y} (hG : 0 ≤ G)
    {D' : RDivisor Y} (h : D'.RLinearlyEquivalent (P + G)) :
    D'.IsPseudoEffectiveOver sY := by
  haveI : AlgebraicGeometry.IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : AlgebraicGeometry.IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have h1 := isPseudoEffectiveOver_of_isRCartierPullback hY hf hfb hD hP
  have h2 := h1.add_of_nonneg hG
  exact h2.of_rLinearlyEquivalent h

end MMP.Mori.RDivisor
