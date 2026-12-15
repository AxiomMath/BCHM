module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BoundaryContainsBase

/-!
# The boundary of a log smooth scheme contains the preimage of the base boundary

Let `(B, D_B)` be a base over a field `k` and `(W, D_W, f)` a log smooth `B`-scheme
(`IsLogSmoothOver`). Then `f⁻¹(Supp D_B) ⊆ D_W`.

## Main results

* `IsLogSmoothOver.preimage_supp_subset_support`: the preimage under `f` of the support of
  `D_B` is contained in the support of the boundary `D_W`.

## Implementation notes

The inclusion is one of underlying sets: `Supp D_B` is `Mori.DivisorWithCoeffs.supp` and the
closed subset underlying `D_W` is `AlgebraicGeometry.Scheme.IdealSheafData.support`. Neither the
hypothesis that `(B, D_B)` is an SNC base nor the reducedness of `D_W` is used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- If `(W, D_W, f)` is a log smooth `B`-scheme over `(B, D_B)`, then `f⁻¹(Supp D_B) ⊆ D_W`. -/
@[mmp "lem_tzn1_log_smooth_base_boundary"]
public theorem IsLogSmoothOver.preimage_supp_subset_support {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) :
    f.base ⁻¹' (DB.supp : Set B) ⊆ (DW.support : Set W) := by
  intro w hw
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase w
  obtain ⟨x, hx⟩ := c.mem_range
  have key := c.isBaseChart.support_comap_suppIdeal_le_support_comap_monoidToricBoundary c.θ c.m
  have e := congrArg (fun g => g x) c.pr_comp_ψ
  simp only [Scheme.Hom.comp_apply] at e
  have hw' : f w ∈ (Mori.DivisorWithCoeffs.suppIdeal DB).support := by
    rw [← SetLike.mem_coe, Mori.DivisorWithCoeffs.coe_support_suppIdeal]; exact hw
  rw [hx] at e
  have h5 := e.symm ▸ hw'
  have h3 := key (x := c.ψ x) (by
    rw [Scheme.IdealSheafData.support_comap]
    exact h5)
  have h4 : x ∈ (DW.comap c.φ).support := by
    rw [c.comap_eq, Scheme.IdealSheafData.support_comap]
    exact h3
  rw [Scheme.IdealSheafData.support_comap] at h4
  rw [← hx]
  exact h4

end MMP
