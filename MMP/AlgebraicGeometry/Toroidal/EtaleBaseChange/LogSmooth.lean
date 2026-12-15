module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.ToroidalCharts

/-!
# An étale base change of a log smooth scheme is log smooth

Let $(B, D_B)$ be an SNC base over a field $k$ (`IsSNCBase`), let $(W, D_W, f)$ be a log smooth
$B$-scheme (`IsLogSmoothOver`), and let $π : B₁ → B$ be an étale morphism with $B₁$ affine and
connected. The étale base change $(W₁, D_{W₁}, f₁)$ of $(W, D_W, f)$ along $π$
(`IsEtaleBaseChange`) consists of the fibre product $W₁ = W ×_B B₁$ with its projections
$g : W₁ → W$ and $f₁ : W₁ → B₁$, and the reduced preimage $D_{W₁}$ of $D_W$ under $g$. It is a log
smooth $B₁$-scheme over the base $(B₁, π⁻¹(D_B)_red)$: at every point $w₁ ∈ W₁$,
`ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange` pulls a toroidal chart
(`ToroidalChartOverBase`) of $W$ at $g(w₁)$ back along $π$ to a toroidal chart of $W₁$ at $w₁$.

## Main results

* `IsEtaleBaseChange.isLogSmoothOver`: the étale base change of a log smooth $B$-scheme along $π$
  is a log smooth $B₁$-scheme over $(B₁, π⁻¹(D_B)_red)$.

## Implementation notes

* The structure morphism of the base $(B₁, π⁻¹(D_B)_red)$ is the composite of $π$ with the
  structure morphism of $B$, and its divisor is `Mori.preimageDivisor` of $π$ and the support
  `Mori.DivisorWithCoeffs.supp` of $D_B$; this is the reduced preimage of $D_B$.
* The predicate `IsLogSmoothOver` does not include the SNC condition on the base, so
  `IsEtaleBaseChange.isLogSmoothOver` does not assert that $(B₁, π⁻¹(D_B)_red)$ is an SNC base.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, arXiv:alg-geom/9707012]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **An étale base change of a log smooth scheme is log smooth.** If $(B, D_B)$ is an SNC base,
$(W, D_W, f)$ is a log smooth $B$-scheme, $π : B₁ → B$ is étale with $B₁$ affine and connected,
and $(W₁, D_{W₁}, f₁)$ is the étale base change of $(W, D_W, f)$ along $π$, then
$(W₁, D_{W₁}, f₁)$ is a log smooth $B₁$-scheme over $(B₁, π⁻¹(D_B)_red)$. -/
@[mmp "lem_tzn1_or_etale_base_log_smooth"]
public theorem IsEtaleBaseChange.isLogSmoothOver {k : Type u} [Field k]
    {B W B₁ W₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {π : B₁ ⟶ B} [Etale π] [IsAffine B₁] [ConnectedSpace B₁]
    {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁} {DW₁ : W₁.IdealSheafData}
    (h : IsEtaleBaseChange f DW π g f₁ DW₁) (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) :
    IsLogSmoothOver (π ≫ sB) (Mori.preimageDivisor π DB.supp) f₁ DW₁ := by
  refine ⟨?_, fun w₁ => ?_⟩
  · rw [h.boundary_eq]
    have e : (DW.comap g).radical =
        Scheme.IdealSheafData.vanishingIdeal (DW.comap g).support :=
      (Scheme.IdealSheafData.vanishingIdeal_support (I := DW.comap g)).symm
    rw [e]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (g.base w₁)
    obtain ⟨c₁, -⟩ := ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange hB hW.isReduced
      h w₁ c
    exact ⟨c₁⟩

end MMP
