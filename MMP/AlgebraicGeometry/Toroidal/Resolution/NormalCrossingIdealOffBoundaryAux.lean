module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.DerivativeIdealOrder
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.DerivativeIdealTransform
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChartAux

/-!
Helpers of card `lem_tsr_res2_snc_ideal_off_boundary`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_snc_ideal_off_boundary` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_snc_ideal_off_boundary

universe u

open CategoryTheory AlgebraicGeometry




/-- A scheme smooth of relative dimension `d ≥ 1` over a field has all irreducible components of
positive dimension. -/
theorem pos_topologicalKrullDim_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d sY]
    (hd : 1 ≤ d) : ∀ Z ∈ irreducibleComponents Y, 0 < topologicalKrullDim Z := by
  haveI : Smooth sY := SmoothOfRelativeDimension.smooth d sY
  have hat : ∀ y : Y, topologicalKrullDimAt Y y = (d : WithBot ℕ∞) := fun y => by
    let e : sY.fiber (sY y) ≃ₜ Y := (sY.fiberHomeo (sY y)).trans
      ((Homeomorph.setCongr
        (Set.eq_univ_of_forall fun y' => Subsingleton.elim (sY y') (sY y))).trans
        (Homeomorph.Set.univ Y))
    rw [← sY.fiberι_asFiber y, ← fiberDimensionAt_eq_of_smoothOfRelativeDimension sY d y]
    exact (topologicalKrullDimAt_eq_of_homeomorph e (sY.asFiber y)).symm
  have hX : TopologicalSpace.Equidimensional Y :=
    equidimensional_of_topologicalKrullDimAt_eq k Y sY hat
  intro Z hZ
  obtain ⟨x, hxZ⟩ := hZ.1.nonempty
  have h1 : topologicalKrullDimAt Y x = topologicalKrullDim Z := by
    rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y sY x]
    refine le_antisymm (iSup₂_le fun D hD => (hX D hD.1 Z hZ).le) ?_
    exact le_iSup₂ (f := fun D (_ : D ∈ {D | D ∈ irreducibleComponents Y ∧ x ∈ D}) =>
      topologicalKrullDim D) Z ⟨hZ, hxZ⟩
  rw [← h1, hat x]
  exact_mod_cast hd

/-- On a smooth scheme over a field whose irreducible components have positive dimension, every
higher derivative of the unit ideal is the unit ideal. -/
theorem higherDerivativeIdeal_top {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [Smooth sX]
    (hdim : ∀ Z ∈ irreducibleComponents X, 0 < topologicalKrullDim Z) (j : ℕ) :
    MMP.Resolution.higherDerivativeIdeal sX (⊤ : X.IdealSheafData) j = ⊤ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MMP.Resolution.higherDerivativeIdeal_succ, ih]
    exact top_le_iff.mp (MMP.Resolution.le_derivativeIdeal sX hdim ⊤)

/-- Higher derivative ideals commute with smooth pull-back. -/
theorem higherDerivativeIdeal_comap {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [Smooth sX] (f : Y ⟶ X) [Smooth f]
    (hf : f ≫ sX = sY) (hdim : ∀ Z ∈ irreducibleComponents X, 0 < topologicalKrullDim Z)
    (I : X.IdealSheafData) (r : ℕ) :
    MMP.Resolution.higherDerivativeIdeal sY (I.comap f) r =
      (MMP.Resolution.higherDerivativeIdeal sX I r).comap f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [MMP.Resolution.higherDerivativeIdeal_succ, MMP.Resolution.higherDerivativeIdeal_succ, ih,
      MMP.Resolution.derivativeIdeal_comap_of_smooth sX sY f hf hdim]

end Helpers_lem_tsr_res2_snc_ideal_off_boundary
