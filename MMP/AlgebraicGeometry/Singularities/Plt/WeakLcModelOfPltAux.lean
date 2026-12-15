module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelComparison
public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.ProperModel
public import MMP.AlgebraicGeometry.Singularities.PltTerminalRestriction
public import MMP.AlgebraicGeometry.Singularities.RealPltAdjunction

/-!
Helpers of card `lem_bsl_plt_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_plt_model` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_plt_model

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open scoped WithZero




section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A proper divisor over a normal variety is exceptional in the sense of the dimension of its
centre exactly when it is exceptional as a divisor over `X`. -/
theorem properDivisorOver_isExceptional_iff (hX : IsNormalVariety ℂ sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (E : ProperDivisorOver ℂ sX) :
    E.IsExceptional ↔ E.toDivisorOver.IsExceptional :=
  E.isExceptional_iff_isExceptional_toDivisorOver hX hn





/-- A scheme separated over `Spec ℂ` is separated. -/
theorem isSeparated_of_isSeparated_structure {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    [IsSeparated sY] : Y.IsSeparated := by
  refine ⟨?_⟩
  have h : Limits.terminal.from Y = sY ≫ Limits.terminal.from (Spec (.of ℂ)) :=
    Limits.terminal.hom_ext _ _
  rw [h]
  infer_instance

end Aux

end Helpers_lem_bsl_plt_model
