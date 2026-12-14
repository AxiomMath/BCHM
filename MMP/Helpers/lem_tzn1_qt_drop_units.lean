module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

  AlgebraicGeometry




lemma exists_addUnit_of_mem_closure_units {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P) {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun j : {j : ι // IsAddUnit (θ (Finsupp.single j 1))} ↦
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1)))) :
    ∃ w : AddUnits P, (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨w, hw⟩ := k.2
    exact ⟨w, by rw [hw]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [TensorProduct.tmul_add]⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by simp [TensorProduct.tmul_neg]⟩






lemma isUnit_of'_addUnit {k : Type u} [CommRing k] {P : Type u} [AddCommMonoid P]
    (w : AddUnits P) : IsUnit (AddMonoidAlgebra.of' k P (w : P)) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k P ((-w : AddUnits P) : P)) ?_
  simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  rfl



end Helpers_lem_tzn1_qt_drop_units
