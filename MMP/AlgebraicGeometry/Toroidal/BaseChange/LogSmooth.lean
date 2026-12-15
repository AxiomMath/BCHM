module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart

/-!
# The base change of a log smooth scheme is log smooth

Let $k$ be an algebraically closed field of characteristic $0$, let $B$ be a $k$-scheme with a
strict normal crossings divisor $D_B$, let $(W, D_W, f)$ be a log smooth $B$-scheme over $(B, D_B)$
(`IsLogSmoothOver`), and let $\beta : (B'', D'') \to (B, D_B)$ be a base modification
(`IsBaseModification`). Let $W''$ be the normalization of the closure of
$W \times_B (B'' \setminus D'')$ in $W \times_B B''$, with projections $g : W'' \to W$ and
$f'' : W'' \to B''$, and boundary $D_{W''} = (g^{-1}(D_W) \cup f''^{-1}(D''))_{\mathrm{red}}$
(`IsNormalizedBaseChange`). Then $(W'', D_{W''}, f'')$ is a log smooth $B''$-scheme over
$(B'', D'')$: every point of $W''$ has a toroidal chart (`ToroidalChartOverBase`).

## Main results

* `IsNormalizedBaseChange.isLogSmoothOver`: the base change $(W'', D_{W''}, f'')$ of a log smooth
  $B$-scheme along a base modification is a log smooth $B''$-scheme.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **The base change of a log smooth scheme is log smooth.** If $(W, D_W, f)$ is a log smooth
$B$-scheme over $(B, D_B)$, $\beta : (B'', D'') \to (B, D_B)$ is a base modification over an
algebraically closed field of characteristic $0$, and $(W'', D_{W''}, f'')$ with $g : W'' \to W$ is
the base change of $(W, D_W, f)$ along $\beta$, then $(W'', D_{W''}, f'')$ is a log smooth
$B''$-scheme. -/
@[mmp "lem_tzn1_base_change_log_smooth"]
public theorem IsNormalizedBaseChange.isLogSmoothOver {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β) :
    IsLogSmoothOver sB'' D'' f'' DW'' := by
  refine ⟨?_, fun w'' => ?_⟩
  · obtain ⟨_, _, _, _, rfl⟩ := hbc
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (g.base w'')
    obtain ⟨c'', -⟩ :=
      ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hbc w'' c
    exact ⟨c''⟩

end MMP
