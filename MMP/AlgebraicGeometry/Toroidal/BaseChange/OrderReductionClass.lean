module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.BasisDerivations
public import MMP.AlgebraicGeometry.Toroidal.Chart.Rank
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdealChartAux

/-!
# Base change preserves the classes `𝒞_n` and `𝒞_n^max`

Let `(W, ℐ, a)` lie in the class `𝒞_n` (resp. `𝒞_n^max`) of `IsLogOrderReductionFunctor`: `W` is a
log smooth `B`-scheme over an SNC base `(B, D_B)` all of whose toroidal charts have relative
logarithmic dimension at most `n`, and `(ℐ, a)` is a marked ideal on `W` with `a ≥ 1` (resp. of
maximal order). Let `β : (B'', D'') ⟶ (B, D_B)` be a base modification and `W''` the base change of
`W` along `β`, with projections `g : W'' ⟶ W`, `f'' : W'' ⟶ B''` and boundary `D_{W''}`. Then
`(W'', ℐ 𝒪_{W''}, a)` lies in `𝒞_n` (resp. `𝒞_n^max`) over `(B'', D'')`.

A chart of `W` at `g(w'')` yields a chart of `W''` at `w''` with the same relative logarithmic
dimension, and all charts at a point have the same relative logarithmic dimension; maximal order
is preserved since the logarithmic derivative ideals commute with the base change.

## Main results

* `IsNormalizedBaseChange.orderReductionClass`: the base change of a triple in `𝒞_n` (resp.
  `𝒞_n^max`) along a base modification lies in `𝒞_n` (resp. `𝒞_n^max`).

## Implementation notes

* As in `IsLogOrderReductionFunctor`, the flag `maxOrder` selects `𝒞_n^max` (`true`) or `𝒞_n`
  (`false`). The conclusion is the defining condition of the class for
  `(W'', ℐ 𝒪_{W''}, a) = (W'', ⟨ℐ.comap g, a⟩)` over `(B'', D'')`, written out.
* No hypothesis `n ≥ -1` is imposed: for `n < -1` the class `𝒞_n` contains only empty schemes,
  and so does its base change.
* The base field is any algebraically closed field of characteristic `0`, rather than `ℂ`.
  Algebraic closedness is used by the toroidal chart constructions, which extract roots of units
  and split group algebras of finite abelian groups.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Base change preserves the classes `𝒞_n` and `𝒞_n^max`.** Let `(W, D_W, f)` be a log smooth
`B`-scheme over an algebraically closed field of characteristic `0` all of whose toroidal
charts have relative logarithmic dimension `≤ n`, and `(ℐ, a)` a marked ideal on `W` with
`a ≥ 1`, of maximal order if `maxOrder = true`. If `β : (B'', D'') ⟶ (B, D_B)` is a base
modification and `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` is the base change of `(W, D_W, f)`
along `β`, then `(B'', D'')` is an SNC base, `(W'', D_{W''}, f'')` is a log smooth `B''`-scheme
all of whose toroidal charts have relative logarithmic dimension `≤ n`, and `(ℐ 𝒪_{W''}, a)` has
`a ≥ 1` and, if `maxOrder = true`, maximal order. -/
@[mmp "lem_tzn1_al_base_change_class"]
public theorem IsNormalizedBaseChange.orderReductionClass {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℤ} {maxOrder : Bool} {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hβ : IsBaseModification sB sB'' DB D'' β) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (hm : 1 ≤ 𝔞.m) (hmax : maxOrder = true → 𝔞.HasMaximalLogOrder f DW) :
    IsSNCBase sB'' D'' ∧ IsLogSmoothOver sB'' D'' f'' DW'' ∧
      (∀ (w'' : W'') (c : ToroidalChartOverBase sB'' D'' f'' DW'' w''),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal W'').m ∧
      (maxOrder = true → MarkedIdeal.HasMaximalLogOrder f'' DW'' ⟨𝔞.I.comap g, 𝔞.m⟩) := by
  have hlog : IsLogSmoothOver sB'' D'' f'' DW'' := hbc.isLogSmoothOver hW hβ
  refine ⟨hβ.isSNCBase_source, hlog, ?_, hm, ?_⟩
  · intro w'' c₂
    obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (g.base w'')
    obtain ⟨c'', hV, hm', ϑ, ε, ι, γ, H⟩ :=
      ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange_derivations hW hβ hbc w'' c
    obtain ⟨-, h2, h3, -, h5, -⟩ := H
    obtain ⟨e, -⟩ := Helpers_lem_tzn1_base_change_derivations_chart_equality.exists_linearEquiv_forms
      (k := k) c.θ c''.θ ϑ ι h2 h3 h5
    have e1 := c''.m_add_finrank_addMonoidHom_eq_relativeLogDimension k
    have e2 := c.m_add_finrank_addMonoidHom_eq_relativeLogDimension k
    have e3 : c''.relativeLogDimension = c.relativeLogDimension := by
      rw [← e1, ← e2, hm', e.finrank_eq]
    obtain ⟨A, hA, hw, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := W'') (U := ⊤) (x := w'') trivial
    have e4 : c₂.relativeLogDimension = c''.relativeLogDimension :=
      (c₂.relativeLogDimension_eq_finrank_logDerivations hlog ⟨A, hA⟩ hw).trans
        (c''.relativeLogDimension_eq_finrank_logDerivations hlog ⟨A, hA⟩ hw).symm
    rw [e4, e3]
    exact hdim _ c
  · intro hmo
    have h1 := (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top f DW 𝔞).1 (hmax hmo)
    refine (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top f'' DW''
      ⟨𝔞.I.comap g, 𝔞.m⟩).2 ?_
    show logDerivativeIdeal f'' DW'' 𝔞.m (𝔞.I.comap g) = ⊤
    rw [hbc.logDerivativeIdeal_comap hW hβ 𝔞.I 𝔞.m]
    show (logDerivativeIdeal f DW 𝔞.m 𝔞.I).comap g = ⊤
    rw [h1]
    exact Scheme.IdealSheafData.comap_top g

end MMP
