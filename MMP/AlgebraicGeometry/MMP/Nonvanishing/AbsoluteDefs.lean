module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Absolute non-vanishing in a given dimension

For $d ≥ 0$, *absolute non-vanishing holds in dimension $d$* if for every normal projective
variety $Y$ over $ℂ$ of dimension $d$ and every $ℝ$-divisor $Δ_Y$ on $Y$ such that $(Y, Δ_Y)$ is
Kawamata log terminal, $Δ_Y$ is big and $K_Y + Δ_Y$ is pseudo-effective, there is an
$ℝ$-divisor $G ≥ 0$ with $K_Y + Δ_Y ∼_ℝ G$.

## Main definitions

* `BCHM.AbsoluteNonvanishing`: absolute non-vanishing holds in dimension $d$.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme `Y` with structure morphism
`sY : Y ⟶ Spec ℂ`. The hypotheses that `Y` is integral, locally Noetherian, normal and
quasi-compact and that `sY` is locally of finite type are quantified as instances. These are all
propositions, implied by `Y` being a normal projective variety, so quantifying over them adds no
data. Projectivity is the explicit hypothesis `Mori.IsProjectiveVariety ℂ sY`.

The klt condition is `Flips.IsKawamataLogTerminal sY d K Δ`, which takes a canonical divisor `K`
of `Y` for dimension `d` as an explicit argument; since `K.IsCanonicalDivisor sY d` forces
$\dim Y = d$, it also encodes the dimension of `Y`. `BCHM.AbsoluteNonvanishing d` asks for the
conclusion for every such canonical divisor `K`. Bigness and pseudo-effectivity are
`Mori.RDivisor.IsBigOver` and `Mori.RDivisor.IsPseudoEffectiveOver` along the structure morphism
`sY`, that is, over `Spec ℂ`, and $∼_ℝ$ is `Mori.RDivisor.RLinearlyEquivalent`. The condition
$G ≥ 0$ is the pointwise order `0 ≤ G` on `RDivisor Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- *Absolute non-vanishing holds in dimension `d`*: for every normal projective variety `Y`
over `ℂ` with canonical divisor `K` of dimension `d` and every `ℝ`-divisor `Δ` on `Y` such that
`(Y, Δ)` is klt, `Δ` is big and `K + Δ` is pseudo-effective, there is an `ℝ`-divisor `G ≥ 0`
with `K + Δ ∼_ℝ G`. -/
@[expose, mmp "def_bfd_absolute_nonvanishing"]
public def AbsoluteNonvanishing (d : ℕ) : Prop :=
  ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY],
    Mori.IsProjectiveVariety ℂ sY →
    ∀ (K : Divisor Y) (Δ : RDivisor Y), IsKawamataLogTerminal sY d K Δ →
      Δ.IsBigOver sY → (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver sY →
      ∃ G : RDivisor Y, 0 ≤ G ∧ (Divisor.toRDivisor K + Δ).RLinearlyEquivalent G

end MMP.BCHM
