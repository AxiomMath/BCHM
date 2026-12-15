module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_model_log_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_model_log_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_model_log_smooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




lemma isReduced_comap_vanishingIdeal {X Y : Scheme.{u}} (h : X ⟶ Y) [Smooth h]
    (T : TopologicalSpace.Closeds Y) :
    IsReduced ((Scheme.IdealSheafData.vanishingIdeal T).comap h).subscheme := by
  let T' : TopologicalSpace.Closeds X := ⟨h.base ⁻¹' (T : Set Y), T.isClosed.preimage h.continuous⟩
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h T T' rfl]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T'

lemma comp_ι_apply_mem {B X Y : Scheme.{u}} (V : B.Opens) (a : X ⟶ Y)
    (g : Y ⟶ V.toScheme) (x : X) : (a ≫ g ≫ V.ι) x ∈ V := by
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (g (a x)).2

end Helpers_lem_tzn1_model_log_smooth
