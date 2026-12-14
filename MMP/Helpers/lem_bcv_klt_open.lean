module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
Helpers of card `lem_bcv_klt_open`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_klt_open` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_klt_open

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





/-- Finitely many positive reals have a positive common lower bound. -/
theorem exists_pos_le_of_forall_pos_klt_open {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (h : ∀ i ∈ T, 0 < ε i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, δ ≤ ε i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, hδT⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (ε a), lt_min hδ (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδT i hi)


section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]






end Geometry



end Helpers_lem_bcv_klt_open
