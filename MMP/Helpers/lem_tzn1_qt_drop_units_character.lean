module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_character`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_character` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_character

open TensorProduct



lemma lift_of_apply {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

lemma exists_of_sub {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp



/-- The map `Pᵍᵖ → Pᵍᵖ ⊗ ℚ`. -/
def jhom (P : Type*) [AddCommMonoid P] :
    Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom

lemma jhom_apply {P : Type*} [AddCommMonoid P] (g : Algebra.GrothendieckAddGroup P) :
    jhom P g = (1 : ℚ) ⊗ₜ[ℤ] g := rfl


/-- The map `P → Pᵍᵖ ⊗ ℚ`. -/
def iota (P : Type*) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (jhom P).comp Algebra.GrothendieckAddGroup.of

lemma iota_apply {P : Type*} [AddCommMonoid P] (p : P) :
    iota P p = (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of p := rfl


lemma exists_iota_eq_of_mem_closure {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P) {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun k : {k : ι // IsAddUnit (θ (Finsupp.single k 1))} =>
      iota P (θ (Finsupp.single k.1 1)))) : ∃ c : P, IsAddUnit c ∧ iota P c = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨_, k.2, rfl⟩
  | zero => exact ⟨0, isAddUnit_zero, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact ⟨c + c', hc.add hc', map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨c, ⟨u, rfl⟩, rfl⟩ := hx
    refine ⟨((-u : AddUnits P) : P), (-u).isAddUnit, ?_⟩
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, AddUnits.neg_add, map_zero]



end Helpers_lem_tzn1_qt_drop_units_character
