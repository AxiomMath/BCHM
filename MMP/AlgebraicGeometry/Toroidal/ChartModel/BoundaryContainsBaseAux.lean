module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_model_boundary_contains_base`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_model_boundary_contains_base` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_model_boundary_contains_base

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





lemma closure_single_eq_top (r : ℕ) :
    AddSubmonoid.closure (Set.range fun i : ULift.{u} (Fin r) => Finsupp.single i 1 :
      Set (ULift.{u} (Fin r) →₀ ℕ)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  clear * -
  induction f using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add a b f _ _ ih =>
    refine add_mem ?_ ih
    have : (Finsupp.single a b : ULift.{u} (Fin r) →₀ ℕ) = b • Finsupp.single a 1 := by
      simp
    rw [this]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self
      (f := fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ)) a)) b


end Helpers_lem_tzn1_model_boundary_contains_base
