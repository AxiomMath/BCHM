module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.TerminalThreefoldEchoFinite
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
Helpers of card `lem_bsl_plt_open`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_plt_open` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_plt_open

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero
open MMP.Mori MMP.Flips





section Aux

/-- A finite family of positive reals has a common lower bound `c`, positive and at most `1`. -/
theorem exists_pos_le_finset' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc1, hc⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨min c (f i), lt_min hc0 (hf i (Finset.mem_insert_self i s)),
      (min_le_left _ _).trans hc1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc j hj)


section LogRes

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]



end LogRes


end Aux

end Helpers_lem_bsl_plt_open
