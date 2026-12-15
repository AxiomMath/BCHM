module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational

/-!
# Big divisors pull back to big divisors

Let `π : Y ⟶ X` be a birational morphism of smooth projective varieties over `ℂ` and `D` a big
`ℝ`-divisor on `X`. Then every `ℝ`-divisor `G` on `Y` that is a pull-back of `D` along `π` is big.

## Main results

* `Mori.RDivisor.IsBigOver.of_isRCartierPullback`: every pull-back of a big `ℝ`-divisor along
  a birational morphism of smooth projective complex varieties is big.

## Implementation notes

Varieties are over `ℂ`, so `X` and `Y` live in `Scheme.{0}`, with structure morphisms
`sX : X ⟶ Spec ℂ` and `sY : Y ⟶ Spec ℂ`; that `π` is a morphism over `ℂ` is `π ≫ sX = sY`.
Smoothness is `AlgebraicGeometry.IsSmoothVariety` of the structure morphisms; the instances
`IsLocallyNoetherian`, `CompactSpace` and `IsNormal` follow from it and are assumed because
`Mori.RDivisor.IsBigOver` and `Flips.IsRCartierPullback` are stated under them. Bigness is
`Mori.RDivisor.IsBigOver` along the structure morphism; it contains the projectivity of `sX`, so
projectivity of `X` is not a separate hypothesis, while projectivity of `Y` is
`IsGrothendieckProjective sY`.

The pull-back of an `ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback π D G` ("`G` is
a pull-back of `D` along `π`"), unique by `Flips.IsRCartierPullback.eq`; on the smooth variety `X`
every `ℝ`-divisor is `ℝ`-Cartier, so a pull-back exists, and
`Mori.RDivisor.IsBigOver.of_isRCartierPullback` asserts that every such `G` is big.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Big divisors pull back to big divisors.** Let `π : Y ⟶ X` be a birational morphism of
smooth projective varieties over `ℂ`, with structure morphisms `sX`, `sY` and `π ≫ sX = sY`. If
`D` is a big `ℝ`-divisor on `X` and `G` is a pull-back of `D` along `π`, then `G` is big. -/
@[mmp "lem_nak_big_pullback"]
public theorem IsBigOver.of_isRCartierPullback {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sY] [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] (hY : IsGrothendieckProjective sY) {π : Y ⟶ X}
    (hπ : π ≫ sX = sY) (hπb : IsBirationalMorphism π) {D : RDivisor X} (hD : D.IsBigOver sX)
    {G : RDivisor Y} (hG : MMP.Flips.IsRCartierPullback π D G) :
    G.IsBigOver sY := by
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ sY).toIsIntegral
  haveI : LocallyOfFiniteType sX := (inferInstance : IsVariety ℂ sX).toLocallyOfFiniteType
  haveI : IsSeparated sX := hD.1.isProper.toIsSeparated
  haveI hp : IsGrothendieckProjective π := IsProjective.of_comp π sX (hπ ▸ hY)
  have h := IsBigOver.comp_of_isRCartierPullback (k := ℂ) (U := Spec (.of ℂ)) (sX := sX) hp hπb hD hG
  rwa [hπ] at h

end MMP.Mori.RDivisor
