module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChartAux

/-!
# Homogenization commutes with pullback along test morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme over an algebraically closed field `k` of
characteristic zero and let `g : W̃ ⟶ W` be a test morphism (`IsTestMorphism`), with `W̃` a scheme
over the base `B̃` with structure morphism `f̃` and boundary `D_{W̃}`. For a marked ideal `(ℐ, a)`
on `W`, the homogenization (`MarkedIdeal.homogenization`) of the pulled back marked ideal
`(g^*ℐ, a)`, formed with the derivations `𝒟_{W̃/B̃}`, is the pullback of the homogenization:
`ℋ(g^*ℐ, a) = g^*ℋ(ℐ, a)`.

The homogenization is a sum of products of the derivative ideals `𝒟^{(≤ i)}(ℐ)`. These commute
with `g^*`, by `IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth` for smooth `g` and by
`IsNormalizedBaseChange.logDerivativeIdeal_comap` for base changes along base modifications, and
pulling back ideal sheaves commutes with sums and products.

## Main results

* `IsTestMorphism.homogenization_comap`: `ℋ(g^*ℐ, a) = g^*ℋ(ℐ, a)`.

## Implementation notes

* The pullback `g^*(ℐ, a)` of a marked ideal is `(ℐ.comap g, a)`.
* Abramovich–Temkin–Włodarczyk assume `a ≥ 1`. For `a = 0` both sides are `(0, 0)`, since the
  pullback of the zero ideal sheaf is zero, so no bound on the marking is assumed.
* The ground field is algebraically closed of characteristic zero, the standing assumption of
  Abramovich–Temkin–Włodarczyk. For test morphisms that are base changes along base
  modifications, the commutation of derivative ideals with pullback
  (`IsNormalizedBaseChange.logDerivativeIdeal_comap`) uses toroidal charts, whose construction
  extracts roots of unity over `k`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace HomogPullbackAux

/-- If derivative ideals commute with `g^*`, so does the homogenization. -/
private theorem homogenization_comap_of_logDerivativeIdeal_comap {B W B' W' : Scheme.{u}}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B'} {DW' : W'.IdealSheafData}
    {g : W' ⟶ W}
    (h : ∀ (a : ℕ) (I : W.IdealSheafData),
      logDerivativeIdeal f' DW' a (I.comap g) = (logDerivativeIdeal f DW a I).comap g)
    (𝔞 : MarkedIdeal W) :
    MarkedIdeal.homogenization f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(MarkedIdeal.homogenization f DW 𝔞).I.comap g, 𝔞.m⟩ := by
  unfold MarkedIdeal.homogenization
  simp only [h]
  congr 1
  have := map_sum (Helpers_lem_tsr_snc_monomial_ideal_chart.comapHom g)
    (fun i ↦ logDerivativeIdeal f DW i 𝔞.I * logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I ^ i)
    (Finset.range 𝔞.m)
  simp only [map_mul, map_pow, Helpers_lem_tsr_snc_monomial_ideal_chart.comapHom_apply] at this
  exact this.symm

end HomogPullbackAux

/-- **Homogenization pulls back.** If `(W, D_W, f)` is a log smooth `B`-scheme over an
algebraically closed field of characteristic zero and `g : W̃ ⟶ W` is a test morphism, `W̃` lying
over `B̃` via `f̃` with boundary `D_{W̃}`, then for every marked ideal `(ℐ, a)` on `W`,
`ℋ(g^*ℐ, a) = g^*ℋ(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_homogenization_pullback"]
public theorem IsTestMorphism.homogenization_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g)
    (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) :
    MarkedIdeal.homogenization f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(MarkedIdeal.homogenization f DW 𝔞).I.comap g, 𝔞.m⟩ := by
  cases hg with
  | of_smooth g =>
    exact HomogPullbackAux.homogenization_comap_of_logDerivativeIdeal_comap
      (fun a I ↦ hW.logDerivativeIdeal_comap_of_smooth g I a) 𝔞
  | of_isNormalizedBaseChange hβ h =>
    exact HomogPullbackAux.homogenization_comap_of_logDerivativeIdeal_comap
      (fun a I ↦ h.logDerivativeIdeal_comap hW hβ I a) 𝔞

end MMP
