module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationIsMonomial
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationMinimal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Logarithmic cleanness descends along étale covers

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over an algebraically closed field
`k` of characteristic zero, let `ℐ ⊆ 𝒪_W` be an ideal sheaf, and let `g_j : Y_j ⟶ W` be a jointly
surjective family of étale morphisms. Each `Y_j` is a log smooth `B`-scheme
`(Y_j, g_j⁻¹(D_W)_red, g_j ≫ f)` by `IsLogSmoothOver.comp_of_smooth`. If the ideal sheaf `g_j^* ℐ`
on `Y_j` is logarithmically clean (`IsLogClean`) for every `j`, then `ℐ` is logarithmically clean.

Write `𝒟^∞(ℐ)` for the logarithmic differential saturation `logDifferentialSaturation` and `ℳ(ℐ)`
for the monomial saturation `monomialSaturation`. Forming `𝒟^∞` commutes with pullback along each
`g_j`, so `𝒟^∞(ℐ) 𝒪_{Y_j} = ℳ(g_j^* ℐ)` is a monomial ideal on each `Y_j`. Monomiality descends
along the jointly surjective étale family `(g_j)`, so `𝒟^∞(ℐ)` is a monomial ideal containing `ℐ`,
hence contains `ℳ(ℐ)`. The inclusion `𝒟^∞(ℐ) ⊆ ℳ(ℐ)` holds for every ideal sheaf `ℐ`.

## Main results

* `IsLogSmoothOver.isLogClean_of_etale_cover`: logarithmic cleanness descends along a jointly
  surjective family of étale morphisms.

## Implementation notes

* The pullback `g_j^* ℐ = ℐ 𝒪_{Y_j}` is `ℐ.comap (g j)` and the boundary `g_j⁻¹(D_W)_red` of
  `Y_j` is `(D_W.comap (g j)).radical`.
* [ATW20] assume a finite family `j < r`; here the family has any index type.
* [ATW20] consider a coherent ideal. Coherence is not used, so no hypothesis on `ℐ` is made.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP

/-- Every ideal sheaf lies in its derivative ideal of order `0`. -/
private theorem le_logDerivativeIdeal_zero {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) : I ≤ logDerivativeIdeal f DW 0 I := by
  refine le_sInf fun J hJ => ?_
  have h : I.comap (⊤ : W.Opens).ι ≤ J.comap (⊤ : W.Opens).ι :=
    Scheme.IdealSheafData.le_def.2 fun V g hg => hJ ⊤ [] le_rfl (fun _ h => by cases h) V g hg
  have key : ∀ K : W.IdealSheafData, (K.comap (⊤ : W.Opens).ι).comap W.topIso.inv = K := by
    intro K
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.topIso_hom, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  rw [← key I, ← key J]
  exact Scheme.IdealSheafData.comap_mono _ h

/-- Forming the differential saturation commutes with smooth pullback. -/
private theorem logDifferentialSaturation_comap_of_smooth {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g]
    (I : W.IdealSheafData) :
    (logDifferentialSaturation f DW I).comap g =
      logDifferentialSaturation (g ≫ f) (DW.comap g).radical (I.comap g) := by
  unfold logDifferentialSaturation
  rw [(Scheme.IdealSheafData.map_gc g).l_iSup]
  exact iSup_congr fun a => (h.logDerivativeIdeal_comap_of_smooth g I a).symm

/-- Monomiality descends along a jointly surjective family of étale morphisms: a toroidal chart
of `Y j` composed with `g j` is a toroidal chart of `W`. -/
private theorem isMonomialIdeal_of_etale_cover {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hred : IsReduced DW.subscheme) {ι : Type v} {Y : ι → Scheme.{u}}
    (g : ∀ j, Y j ⟶ W) [∀ j, Etale (g j)] (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (N : W.IdealSheafData)
    (hN : ∀ j, IsMonomialIdeal sB DB (g j ≫ f) (DW.comap (g j)).radical (N.comap (g j))) :
    IsMonomialIdeal sB DB f DW N := by
  intro w
  obtain ⟨j, y, rfl⟩ := hg w
  obtain ⟨c, S, hS⟩ := hN j y
  haveI := c.etale_φ
  refine ⟨{
    V := c.V
    r := c.r
    u := c.u
    isBaseChart := Scheme.Hom.comp_apply (g j) f y ▸ c.isBaseChart
    Q := c.Q
    θ := c.θ
    injective_gp := c.injective_gp
    not_isAddUnit := c.not_isAddUnit
    m := c.m
    U := c.U
    φ := c.φ ≫ g j
    etale_φ := inferInstance
    mem_range := by
      obtain ⟨x, hx⟩ := c.mem_range
      exact ⟨x, (Scheme.Hom.comp_apply c.φ (g j) x).trans (congrArg (fun z => (g j).base z) hx)⟩
    range_subset := by simpa only [Category.assoc] using c.range_subset
    ψ := c.ψ
    etale_ψ := c.etale_ψ
    pr_comp_ψ := c.pr_comp_ψ.trans (Category.assoc _ _ _).symm
    comap_eq := (Scheme.IdealSheafData.comap_comp _ _ _).trans
      ((congrArg (fun K : (Y j).IdealSheafData => K.comap c.φ)
        (Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
          hred (g j))).symm.trans c.comap_eq) }, S,
    (Scheme.IdealSheafData.comap_comp N c.φ (g j)).trans hS⟩

/-- **Logarithmic cleanness descends along étale covers.** Let `(W, D_W, f)` be a log smooth
`B`-scheme and `g j : Y j ⟶ W` a jointly surjective family of étale morphisms, each `Y j` with
the log smooth structure `(Y j, (D_W.comap (g j)).radical, g j ≫ f)`. If every pullback
`ℐ.comap (g j)` is logarithmically clean, then `ℐ` is logarithmically clean. -/
@[mmp "prop_tzn1_al_general_case_log_clean_descends"]
public theorem IsLogSmoothOver.isLogClean_of_etale_cover {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {ι : Type v} {Y : ι → Scheme.{u}}
    (g : ∀ j, Y j ⟶ W) [∀ j, Etale (g j)] (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (I : W.IdealSheafData)
    (hI : ∀ j, IsLogClean sB (g j ≫ f) (DW.comap (g j)).radical (I.comap (g j))) :
    IsLogClean sB f DW I := by
  have hN : IsMonomialIdeal sB DB f DW (logDifferentialSaturation f DW I) :=
    isMonomialIdeal_of_etale_cover hW.isReduced g hg _ fun j => by
      rw [logDifferentialSaturation_comap_of_smooth hW (g j) I, hI j]
      exact (hW.comp_of_smooth (g j)).isMonomialIdeal_monomialSaturation _
  exact le_antisymm (logDifferentialSaturation_le_monomialSaturation sB f DW I)
    (hW.monomialSaturation_le hN ((le_logDerivativeIdeal_zero f DW I).trans
      (le_iSup (fun a => logDerivativeIdeal f DW a I) 0)))

end MMP
