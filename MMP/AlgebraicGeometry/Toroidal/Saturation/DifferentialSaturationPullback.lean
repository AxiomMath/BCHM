module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturation

/-!
# Differential saturation under smooth pullback and base change

Let `(W, D_W, f)` be a log smooth `B`-scheme and `g : W' ⟶ W` a test morphism (`IsTestMorphism`):
either a smooth morphism, with `W'` the log smooth `B`-scheme `(W', g⁻¹(D_W)_red, g ≫ f)` of
`IsLogSmoothOver.comp_of_smooth`, or the projection of the base change of `W` along a base
modification `(B'', D'') ⟶ (B, D_B)`, a log smooth `B''`-scheme by
`IsNormalizedBaseChange.isLogSmoothOver`. Write `B'` for the base of `W'`. Then the differential
saturation commutes with extension of ideals along `g`: for every ideal sheaf `ℐ ⊆ 𝒪_W`,
`𝒟^∞_{W'/B'}(ℐ 𝒪_{W'}) = 𝒟^∞_{W/B}(ℐ) 𝒪_{W'}`.

Indeed each derivative ideal `𝒟^{(≤ a)}` commutes with extension along `g`, and extension of
ideals commutes with the union of an increasing chain.

## Main results

* `IsTestMorphism.logDifferentialSaturation_comap`:
  `𝒟^∞_{W'/B'}(ℐ 𝒪_{W'}) = 𝒟^∞_{W/B}(ℐ) 𝒪_{W'}` for a test morphism `g : W' ⟶ W`.

## Implementation notes

* The two kinds of morphism are the two constructors of `IsTestMorphism`, which records the new
  base `B'` together with the structure morphism and boundary of `W'`.
* The extension `ℐ 𝒪_{W'}` of an ideal sheaf `ℐ` along `g` is its pullback `ℐ.comap g`.
* Abramovich–Temkin–Włodarczyk consider coherent ideals; every ideal sheaf on the locally
  Noetherian scheme `W` is coherent, so no such hypothesis is stated.
* Abramovich–Temkin–Włodarczyk work over `ℂ`. The comparison of derivative ideals under base
  change uses toroidal charts of the base change, whose construction needs all roots of unity in
  the field together with characteristic `0`; the base field is an arbitrary algebraically closed
  field of characteristic `0`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Differential saturation pulls back along test morphisms.** If `(W, D_W, f)` is a log smooth
`B`-scheme over an algebraically closed field of characteristic `0` and `g : W' ⟶ W` is a test
morphism (smooth, or the base change along a base modification), `W'` lying over its base `B'` via
`f'` with boundary `D_{W'}`, then for every ideal sheaf `ℐ` on `W`,
`𝒟^∞_{W'/B'}(ℐ 𝒪_{W'}) = 𝒟^∞_{W/B}(ℐ) 𝒪_{W'}`. -/
@[mmp "lem_tzn1_or_differential_saturation_pullback"]
public theorem IsTestMorphism.logDifferentialSaturation_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    (I : W.IdealSheafData) :
    logDifferentialSaturation f' DW' (I.comap g) = (logDifferentialSaturation f DW I).comap g := by
  unfold logDifferentialSaturation
  rw [(Scheme.IdealSheafData.map_gc g).l_iSup]
  cases hg with
  | of_smooth g =>
    exact iSup_congr fun a ↦ hW.logDerivativeIdeal_comap_of_smooth g I a
  | of_isNormalizedBaseChange hβ h =>
    exact iSup_congr fun a ↦ h.logDerivativeIdeal_comap hW hβ I a

end MMP
