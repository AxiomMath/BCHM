module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPart
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanSaturationPullback

/-!
# Weighted monomial parts pull back along test morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme over an algebraically closed field `k` of
characteristic zero, and let `g : W̃ ⟶ W` be a test morphism (`IsTestMorphism`), with `W̃` a scheme
over the base `(B̃, D_{B̃})` with structure morphism `f̃` and boundary `D_{W̃}`. For a marked ideal
`(ℐ, a)` on `W` whose ideal `ℐ` is logarithmically clean (`IsLogClean`), the weighted monomial part
(`MarkedIdeal.weightedMonomialPart`) of the pulled back marked ideal `(g^*ℐ, a)` is the pullback of
the monomial saturation: `𝒲(g^*ℐ, a) = (g^*ℳ(ℐ), a)`.

Indeed `𝒲(g^*ℐ, a) = (ℳ(g^*ℐ), a)` by definition, and for a logarithmically clean `ℐ` the monomial
saturation commutes with pullback along smooth morphisms and along base changes by base
modifications, `ℳ(g^*ℐ) = g^*ℳ(ℐ)`.

## Main results

* `IsTestMorphism.weightedMonomialPart_comap`: `𝒲(g^*ℐ, a) = (g^*ℳ(ℐ), a)` for a test
  morphism `g` and a logarithmically clean `ℐ`.

## Implementation notes

* The pullback `g^*ℐ = ℐ 𝒪_{W̃}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap ℐ g`, and the
  pulled back marked ideal is `⟨ℐ.comap g, a⟩`.
* Abramovich, Temkin and Włodarczyk assume `a ≥ 1`. The weighted monomial part keeps the
  marking and only replaces the ideal by its monomial saturation, so the identity does not depend
  on `a` and no bound on the marking is assumed.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; the base field is an algebraically closed
  field of characteristic `0`, the setting in which monomial ideals are characterised by stability
  under derivations and in which monomial ideals stay monomial under base change.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Weighted monomial parts pull back.** If `(W, D_W, f)` is a log smooth `B`-scheme over an
algebraically closed field of characteristic `0`, `g : W̃ ⟶ W` is a test morphism, `W̃` lying
over `(B̃, D_{B̃})` with structure morphism `f̃` and boundary `D_{W̃}`, and `(ℐ, a)` is a marked
ideal on `W` with `ℐ` logarithmically clean, then `𝒲(g^*ℐ, a) = (g^*ℳ(ℐ), a)`. -/
@[mmp "lem_tzn1_mk_functorial_monomial"]
public theorem IsTestMorphism.weightedMonomialPart_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (h𝔞 : IsLogClean sB f DW 𝔞.I) :
    MarkedIdeal.weightedMonomialPart sB' f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(monomialSaturation sB f DW 𝔞.I).comap g, 𝔞.m⟩ := by
  have h := hg.monomialSaturation_comap hW h𝔞
  unfold MarkedIdeal.weightedMonomialPart
  simp only [h]

end MMP
