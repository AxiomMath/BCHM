module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.BaseChange
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationIsMonomial
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationMinimal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# Logarithmic cleanness pulls back

Let `(W, D_W, f)` be a log smooth `B`-scheme over a base `(B, D_B)` lying over an algebraically
closed field `k` of characteristic zero, and let `g : W' ⟶ W` be either a smooth morphism, `W'`
being a log smooth `B`-scheme with structure morphism `f ∘ g` and boundary `g⁻¹(D_W)_red`
(`IsLogSmoothOver.comp_of_smooth`), or the projection of the base change of `W` along a base
modification `(B'', D'') ⟶ (B, D_B)`, a log smooth `B''`-scheme
(`IsNormalizedBaseChange.isLogSmoothOver`). Both kinds are the test morphisms `IsTestMorphism`.
If an ideal sheaf `ℐ` on `W` is logarithmically clean (`IsLogClean`), then so is its extension
`ℐ 𝒪_{W'}`.

Indeed the differential saturation commutes with these pullbacks, so
`𝒟^∞_{W'/B'}(ℐ 𝒪_{W'}) = 𝒟^∞_{W/B}(ℐ) 𝒪_{W'} = ℳ(ℐ) 𝒪_{W'}`. This ideal is monomial and contains
`ℐ 𝒪_{W'}`, so it contains `ℳ(ℐ 𝒪_{W'})`; conversely `𝒟^∞` always lies in `ℳ`.

## Main results

* `IsTestMorphism.isLogClean_comap`: the pullback of a logarithmically clean ideal along a test
  morphism is logarithmically clean.

## Implementation notes

* The extension `ℐ 𝒪_{W'}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap ℐ g`.
* The two kinds of morphism are the two constructors of `IsTestMorphism`, which records the new
  base `(B', D_{B'})`, structure morphism `f'` and boundary `D_{W'}`.
* [ATW20] considers coherent ideals; an ideal sheaf is quasi-coherent, and coherence is not
  assumed.
* [ATW20] works over `ℂ`; here the base field is an algebraically closed field of characteristic
  `0`, the setting in which monomial saturations are monomial ideals and monomial ideals stay
  monomial under base change.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private theorem isLogClean_comap_aux {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hW' : IsLogSmoothOver sB' DB' f' DW') {I : W.IdealSheafData}
    (hD : logDifferentialSaturation f' DW' (I.comap g) = (monomialSaturation sB f DW I).comap g)
    (hN : IsMonomialIdeal sB' DB' f' DW' ((monomialSaturation sB f DW I).comap g)) :
    IsLogClean sB' f' DW' (I.comap g) := by
  refine (logDifferentialSaturation_le_monomialSaturation sB' f' DW' (I.comap g)).antisymm ?_
  rw [hD]
  refine hW'.monomialSaturation_le hN ?_
  have h : I ≤ monomialSaturation sB f DW I :=
    le_sInf fun J hJ V g hg => hJ V [] (fun _ h => by cases h) g hg
  exact (Scheme.IdealSheafData.map_gc g).monotone_l h

/-- **Logarithmic cleanness pulls back.** If `(W, D_W, f)` is a log smooth `B`-scheme over an
algebraically closed field of characteristic `0`, `g : W' ⟶ W` is a test morphism (a smooth
morphism, or the base change along a base modification), `W'` lying over `(B', D_{B'})` with
structure morphism `f'` and boundary `D_{W'}`, and `ℐ` is a logarithmically clean ideal sheaf on
`W`, then `ℐ 𝒪_{W'}` is logarithmically clean. -/
@[mmp "lem_tzn1_or_log_clean_pullback"]
public theorem IsTestMorphism.isLogClean_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    {I : W.IdealSheafData} (hI : IsLogClean sB f DW I) :
    IsLogClean sB' f' DW' (I.comap g) := by
  have hD := hg.logDifferentialSaturation_comap hW I
  have hD' : logDifferentialSaturation f' DW' (I.comap g) =
      (monomialSaturation sB f DW I).comap g := by
    rw [hD]
    exact congrArg (fun J => J.comap g) hI
  have hM := hW.isMonomialIdeal_monomialSaturation I
  cases hg with
  | of_smooth g =>
    exact isLogClean_comap_aux (hW.comp_of_smooth g) hD'
      (hM.comap_of_smooth g)
  | of_isNormalizedBaseChange hβ h =>
    exact isLogClean_comap_aux (h.isLogSmoothOver hW hβ) hD'
      (IsMonomialIdeal.comap_of_isNormalizedBaseChange hM hW hβ h)

end MMP
