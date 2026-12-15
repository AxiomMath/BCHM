module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothChart

/-!
# Strict smooth pullback of a log smooth scheme

Let `B` be a scheme over a field `k` with a divisor `D_B`, `(W, D_W, f)` a log smooth `B`-scheme
and `g : W' ⟶ W` a smooth morphism. Then `W'`, with the boundary `g⁻¹(D_W)_red` and the
structure morphism `g ≫ f`, is a log smooth `B`-scheme.

## Main results

* `MMP.IsLogSmoothOver.comp_of_smooth`: if `(W, D_W, f)` is a log smooth `B`-scheme and
  `g : W' ⟶ W` is smooth, then `(W', g⁻¹(D_W)_red, g ≫ f)` is a log smooth `B`-scheme.

## Implementation notes

* The scheme-theoretic preimage `g⁻¹(D_W)` is the pullback of the ideal sheaf `D_W` along `g`,
  and its reduction `g⁻¹(D_W)_red` is the radical of that ideal sheaf.
* The pair `(B, D_B)` is not assumed to have simple normal crossings.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- If `(W, D_W, f)` is a log smooth `B`-scheme and `g : W' ⟶ W` is smooth, then
`(W', g⁻¹(D_W)_red, g ≫ f)` is a log smooth `B`-scheme. -/
@[mmp "lem_tzn1_strict_smooth_pullback"]
public theorem IsLogSmoothOver.comp_of_smooth {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g] :
    IsLogSmoothOver sB DB (g ≫ f) (DW.comap g).radical := by
  refine ⟨?_, fun w' => ?_⟩
  · have e : (DW.comap g).radical = Scheme.IdealSheafData.vanishingIdeal (DW.comap g).support :=
      (Scheme.IdealSheafData.vanishingIdeal_support (I := DW.comap g)).symm
    rw [e]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase (g.base w')
    obtain ⟨n, U'', ψ'', h1, h2, h3, h4, h5, h6, -⟩ :=
      ToroidalChartOverBase.exists_chart_of_smooth g w' c
    exact ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB (g ≫ f) (DW.comap g).radical w' c.V c.r c.u
      c.isBaseChart c.Q _ _ c.θ c.injective_gp c.not_isAddUnit (c.m + n) U''
      (U''.ι ≫ pullback.snd c.φ g) h2 h3 h4 ψ'' h1 h5 h6⟩

end MMP
