module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.BaseChange
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationMinimal
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationIsMonomial
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# The monomial saturation of a logarithmically clean ideal pulls back

Let `(W, D_W, f)` be a log smooth `B`-scheme and `g : W' ⟶ W` a test morphism (`IsTestMorphism`):
either a smooth morphism, `W'` carrying the structure morphism `f ∘ g` and the boundary
`g⁻¹(D_W)_red`, or the projection of the base change of `W` along a base modification
`(B'', D'') ⟶ (B, D_B)`. If `ℐ ⊆ 𝒪_W` is logarithmically clean (`IsLogClean`), then the monomial
saturation commutes with the pullback along `g`: `ℳ(ℐ 𝒪_{W'}) = ℳ(ℐ) 𝒪_{W'}`
(`monomialSaturation`).

Writing `B'` for the base of `W'`, the differential saturation commutes with pullback, so
`𝒟^∞_{W'/B'}(ℐ 𝒪_{W'}) = 𝒟^∞_{W/B}(ℐ) 𝒪_{W'} = ℳ(ℐ) 𝒪_{W'}`. The ideal `ℳ(ℐ) 𝒪_{W'}` is monomial
and contains `ℐ 𝒪_{W'}`, so it contains `ℳ(ℐ 𝒪_{W'})` by minimality of the monomial saturation;
conversely it equals `𝒟^∞_{W'/B'}(ℐ 𝒪_{W'})`, which lies in `ℳ(ℐ 𝒪_{W'})`.

## Main results

* `IsTestMorphism.monomialSaturation_comap`: `ℳ(g^*ℐ) = g^*ℳ(ℐ)` for a logarithmically clean `ℐ`
  and a test morphism `g`.

## Implementation notes

* The extension `ℐ 𝒪_{W'}` of `ℐ` along `g` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* The two kinds of test morphism in [ATW20] (a smooth morphism, a base change along a base
  modification) are the two constructors of `IsTestMorphism`.
* [ATW20] works over `ℂ`; here the base field is an algebraically closed field of characteristic
  `0`, the hypotheses under which monomial saturations are monomial and monomial ideals extend to
  monomial ideals along base changes.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **The monomial saturation of a logarithmically clean ideal pulls back.** If `(W, D_W, f)` is a
log smooth `B`-scheme over an algebraically closed field of characteristic `0`, `g : W' ⟶ W` is a
test morphism, `W'` lying over `(B', D_{B'})` with structure morphism `f'` and boundary `D_{W'}`,
and `ℐ` is logarithmically clean on `W`, then `ℳ(ℐ 𝒪_{W'}) = ℳ(ℐ) 𝒪_{W'}`. -/
@[mmp "lem_tzn1_or_log_clean_pullback_saturation"]
public theorem IsTestMorphism.monomialSaturation_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    {I : W.IdealSheafData} (hI : IsLogClean sB f DW I) :
    monomialSaturation sB' f' DW' (I.comap g) = (monomialSaturation sB f DW I).comap g := by
  have hdiff := hg.logDifferentialSaturation_comap hW I
  rw [hI] at hdiff
  have hIM : I ≤ monomialSaturation sB f DW I :=
    le_sInf fun J hJ V s hs => hJ V [] (fun _ h => by cases h) s hs
  have hle : I.comap g ≤ (monomialSaturation sB f DW I).comap g :=
    (Scheme.IdealSheafData.map_gc g).monotone_l hIM
  have hge : (monomialSaturation sB f DW I).comap g ≤ monomialSaturation sB' f' DW' (I.comap g) :=
    hdiff ▸ logDifferentialSaturation_le_monomialSaturation sB' f' DW' (I.comap g)
  refine le_antisymm ?_ hge
  cases hg with
  | of_smooth g =>
    exact (hW.comp_of_smooth g).monomialSaturation_le
      ((hW.isMonomialIdeal_monomialSaturation I).comap_of_smooth g) hle
  | of_isNormalizedBaseChange hβ h =>
    exact (h.isLogSmoothOver hW hβ).monomialSaturation_le
      ((hW.isMonomialIdeal_monomialSaturation I).comap_of_isNormalizedBaseChange hW hβ h) hle

end MMP
