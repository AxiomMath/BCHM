module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Reducedness of vanishing ideals, used to show that local models of toroidal charts are log smooth
(`MMP/AlgebraicGeometry/Toroidal/ChartModel/LogSmooth.lean`).
-/

@[expose] public section

namespace MMP.ChartModelLogSmooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




lemma isReduced_comap_vanishingIdeal {X Y : Scheme.{u}} (h : X ⟶ Y) [Smooth h]
    (T : TopologicalSpace.Closeds Y) :
    IsReduced ((Scheme.IdealSheafData.vanishingIdeal T).comap h).subscheme := by
  let T' : TopologicalSpace.Closeds X := ⟨h.base ⁻¹' (T : Set Y), T.isClosed.preimage h.continuous⟩
  rw [MMP.SmoothChartBoundaryIdeal.comap_vanishingIdeal_of_smooth h T T' rfl]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T'

lemma comp_ι_apply_mem {B X Y : Scheme.{u}} (V : B.Opens) (a : X ⟶ Y)
    (g : Y ⟶ V.toScheme) (x : X) : (a ≫ g ≫ V.ι) x ∈ V := by
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (g (a x)).2

end MMP.ChartModelLogSmooth
