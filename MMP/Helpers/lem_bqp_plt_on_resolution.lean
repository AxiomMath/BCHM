module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization

/-!
Helpers of card `lem_bqp_plt_on_resolution`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_plt_on_resolution` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_plt_on_resolution

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]




end Aux

/-- A finite family of positive reals has a common lower bound `c`, positive and at most `1`. -/
theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

end Helpers_lem_bqp_plt_on_resolution
