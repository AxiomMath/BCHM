module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChart

/-!
# Restriction of a centre to a submanifold

This file proves that a centre restricts to a centre on a submanifold. Consider a morphism
$f : W ⟶ B$ with boundary $D_W$ on $W$, log smooth over the base $(B, D_B)$ (`IsLogSmoothOver`), a
centre $(K, d)$ on $(W, D_W, f)$ (`IsToroidalCentre`), and a $B$-submanifold $H$ of $W$
(`IsSubmanifoldOverBase`) whose ideal sheaf $𝓘_H$ is contained in the ideal
`weightedSectionIdeal K d 1` of sections of weight one. Write $D_H = (D_W ∩ H)_{red}$ and $f|_H$
for the restriction of $f$ to $H$; the triple $(H, D_H, f|_H)$ is log smooth over $(B, D_B)$ by
`IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`. The restriction $(K 𝒪_H, d)$ of $(K, d)$ to
$H$ is then a centre on $(H, D_H, f|_H)$. The vanishing locus $V(K 𝒪_H)$ equals $H ∩ V(K)$, and at
every point of $H ∩ V(K)$ a chart of $W$ adapted to $(K, d)$ in which $H$ is cut out by an initial
segment of the chart parameters restricts to a chart of $H$ adapted to $(K 𝒪_H, d)$
(`IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase`).

## Main results

* `IsToroidalCentre.subscheme_of_isSubmanifoldOverBase`: if $(K, d)$ is a centre on $(W, D_W, f)$
  and $H$ is a $B$-submanifold with $𝓘_H$ contained in `weightedSectionIdeal K d 1`, then
  $(K 𝒪_H, d)$ is a centre on $(H, (D_W ∩ H)_{red}, f|_H)$.

## Implementation notes

* The submanifold is given by its ideal sheaf `H : W.IdealSheafData`, with underlying scheme
  `H.subscheme` and closed immersion `H.subschemeι`, and the boundary $D_W$ by its ideal sheaf
  `DW : W.IdealSheafData`. The restricted ideal $K 𝒪_H$ is `K.comap H.subschemeι`, the boundary
  $D_H$ is `(DW.comap H.subschemeι).radical` and $f|_H$ is `H.subschemeι ≫ f`, as in
  `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`.
* The inclusion of $𝓘_H$ in `weightedSectionIdeal K d 1` is the order
  `H ≤ weightedSectionIdeal K d 1` of ideal sheaves.
* The base field `k` is an arbitrary field of characteristic zero. Characteristic zero is needed
  by `IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase` for the logarithmic
  derivations used to build charts of `W` adapted to `(K, d)` and compatible with `H`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*], arXiv:2003.03659
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- If $(K, d)$ is a centre on the log smooth $B$-scheme $(W, D_W, f)$ and $H$ is a $B$-submanifold
whose ideal sheaf lies in `weightedSectionIdeal K d 1`, then $(K 𝒪_H, d)$ is a centre on the log
smooth $B$-scheme $(H, (D_W ∩ H)_{red}, f|_H)$. -/
@[mmp "lem_tzn1_cb_restricted_center"]
public theorem IsToroidalCentre.subscheme_of_isSubmanifoldOverBase {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {H : W.IdealSheafData} {n : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H n) (hHK : H ≤ weightedSectionIdeal K d 1) :
    IsToroidalCentre sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical
      (K.comap H.subschemeι) d := by
  refine ⟨hK.pos, fun h hh => ?_⟩
  have hhK : H.subschemeι.base h ∈ K.support := by
    rw [Scheme.IdealSheafData.support_comap] at hh
    exact hh
  obtain ⟨c, nc, hn, r, q, hl, hq, hadapt, hideal, φH, ψH, h1, h2, h3, hE, hmem, hrange, hEψ,
    hpr, hcomap, hKH⟩ :=
    IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase hW hK hH hHK h hhK
  haveI := hE
  haveI := hEψ
  exact ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB (H.subschemeι ≫ f)
    (DW.comap H.subschemeι).radical h c.V c.r c.u c.isBaseChart c.Q _ _ c.θ c.injective_gp
    c.not_isAddUnit (c.m - n) _ φH hE hmem hrange ψH hEψ hpr hcomap,
    nc - n, Nat.sub_le_sub_right hn n, r, q, hq, hKH⟩

end MMP

end
