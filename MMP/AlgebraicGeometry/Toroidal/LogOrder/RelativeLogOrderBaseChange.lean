module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal

/-!
# Logarithmic order under base change

Let `k` be an algebraically closed field of characteristic `0`, let `(W, D_W, f)` be a log smooth
`B`-scheme over an SNC base `(B, D_B)` over `k`, let `β : (B'', D'') ⟶ (B, D_B)` be a base
modification, and let `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` be the base change of `(W, D_W, f)`
along `β`. For an ideal sheaf `ℐ ⊆ 𝒪_W` and a point `w'' ∈ W''`, the relative logarithmic order of
`ℐ 𝒪_{W''}` over `B''` at `w''` equals the relative logarithmic order of `ℐ` over `B` at `g(w'')`:
`logord_{ℐ𝒪_{W''}/B''}(w'') = logord_{ℐ/B}(g(w''))`.

## Main results

* `IsNormalizedBaseChange.logOrder_comap`: the relative logarithmic order of `ℐ 𝒪_{W''}` over
  `B''` at `w''` equals that of `ℐ` over `B` at `g(w'')`.

## Implementation notes

* The base change is given by the characteristic predicate `IsNormalizedBaseChange`, so the
  statement holds for every `(W'', g, f'', D_{W''})` satisfying it.
* The extension `ℐ 𝒪_{W''}` of `ℐ` along `g` is the pullback `ℐ.comap g`.
* The field `k` is arbitrary among algebraically closed fields of characteristic `0`; these are
  the hypotheses of `IsNormalizedBaseChange.logDerivativeIdeal_comap`, under which logarithmic
  derivative ideals commute with base change.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Logarithmic order under base change.** If `(W, D_W, f)` is a log smooth `B`-scheme,
`β : (B'', D'') ⟶ (B, D_B)` is a base modification over an algebraically closed field of
characteristic `0`, and `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` is the base change of
`(W, D_W, f)` along `β`, then for every ideal sheaf `ℐ` on `W` and every `w'' ∈ W''`,
`logord_{ℐ𝒪_{W''}/B''}(w'') = logord_{ℐ/B}(g(w''))`. -/
@[mmp "lem_tzn1_or_log_order_base_change"]
public theorem IsNormalizedBaseChange.logOrder_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β)
    (I : W.IdealSheafData) (w'' : W'') :
    logOrder f'' DW'' (I.comap g) w'' = logOrder f DW I (g.base w'') := by
  unfold logOrder
  refine iInf_congr fun a => ?_
  rw [hbc.logDerivativeIdeal_comap hW hβ I a]
  have h : ∀ J : W.IdealSheafData,
      IdealSheafData.stalk (J.comap g) w'' = ⊤ ↔ IdealSheafData.stalk J (g.base w'') = ⊤ := by
    intro J
    rw [IdealSheafData.stalk_eq_top_iff_notMem_support, IdealSheafData.stalk_eq_top_iff_notMem_support,
      Scheme.IdealSheafData.support_comap]
    exact Iff.rfl
  simp only [h]

end MMP
