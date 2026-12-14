module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_face_splitting`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_face_splitting` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_face_splitting

universe u

open Algebra

abbrev Fgp {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    AddSubgroup (GrothendieckAddGroup Q) :=
  AddSubgroup.closure (GrothendieckAddGroup.of '' (F : Set Q))

abbrev Wsub {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    AddSubmonoid (GrothendieckAddGroup Q) :=
  AddMonoidHom.mrange (GrothendieckAddGroup.of (M := Q)) ⊔ (Fgp F).toAddSubmonoid

theorem exists_of_sub {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (GrothendieckAddGroup.of a : GrothendieckAddGroup M) = AddLocalization.mk a 0 := by
      rfl
    have h2 : (GrothendieckAddGroup.of (s : M) : GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := by
      rfl
    rw [this, h2, GrothendieckAddGroup.mk_sub_mk]
    simp

theorem addFG_of_isAddFG {M : Type*} [AddCommMonoid M] [IsAddFG M] : AddMonoid.FG M := by
  obtain ⟨S, hS⟩ := (inferInstance : IsAddFG M).out
  exact ⟨⟨S, hS⟩⟩

theorem mem_Fgp_iff {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    (g : GrothendieckAddGroup Q) :
    g ∈ Fgp F ↔ ∃ f ∈ F, ∃ f' ∈ F,
      g = GrothendieckAddGroup.of f - GrothendieckAddGroup.of f' := by
  constructor
  · intro hg
    let S : AddSubgroup (GrothendieckAddGroup Q) :=
      { carrier := {g | ∃ f ∈ F, ∃ f' ∈ F,
          g = GrothendieckAddGroup.of f - GrothendieckAddGroup.of f'}
        zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, a', ha', rfl⟩ ⟨b, hb, b', hb', rfl⟩
          refine ⟨a + b, F.add_mem ha hb, a' + b', F.add_mem ha' hb', ?_⟩
          simp only [map_add]; abel
        neg_mem' := by
          rintro _ ⟨a, ha, a', ha', rfl⟩
          exact ⟨a', ha', a, ha, by abel⟩ }
    have : Fgp F ≤ S := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, 0, F.zero_mem, by simp⟩
    exact this hg
  · rintro ⟨f, hf, f', hf', rfl⟩
    exact sub_mem (AddSubgroup.subset_closure ⟨f, hf, rfl⟩)
      (AddSubgroup.subset_closure ⟨f', hf', rfl⟩)

theorem mem_Wsub_iff {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    (x : GrothendieckAddGroup Q) :
    x ∈ Wsub F ↔ ∃ a : Q, ∃ f ∈ F, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of f := by
  constructor
  · intro hx
    obtain ⟨y, ⟨a, rfl⟩, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
    obtain ⟨f, hf, f', hf', rfl⟩ := (mem_Fgp_iff F z).1 hz
    refine ⟨a + f, f', hf', ?_⟩
    simp only [map_add]; abel
  · rintro ⟨a, f, hf, rfl⟩
    refine AddSubmonoid.mem_sup.2 ⟨GrothendieckAddGroup.of a, ⟨a, rfl⟩,
      -GrothendieckAddGroup.of f, ?_, by abel⟩
    exact (Fgp F).neg_mem (AddSubgroup.subset_closure ⟨f, hf, rfl⟩)


theorem Fgp_le_Wsub {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    {x : GrothendieckAddGroup Q} (hx : x ∈ Fgp F) : x ∈ Wsub F :=
  AddSubmonoid.mem_sup_right (show x ∈ (Fgp F).toAddSubmonoid from hx)



theorem lift_of' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m := by
  have := GrothendieckAddGroup.lift.symm_apply_apply f
  rw [GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

theorem lift_injective' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub x
  rw [map_sub, lift_of', lift_of', sub_eq_zero] at hx
  rw [hf hx, sub_self]

abbrev Qbar {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    AddSubmonoid (GrothendieckAddGroup Q ⧸ Fgp F) :=
  AddMonoidHom.mrange ((QuotientAddGroup.mk' (Fgp F)).comp (GrothendieckAddGroup.of (M := Q)))

theorem mem_Qbar_iff {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    (y : GrothendieckAddGroup Q ⧸ Fgp F) :
    y ∈ Qbar F ↔ ∃ w ∈ Wsub F, (w : GrothendieckAddGroup Q ⧸ Fgp F) = y := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨GrothendieckAddGroup.of a, AddSubmonoid.mem_sup_left ⟨a, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, f, hf, rfl⟩ := (mem_Wsub_iff F w).1 hw
    refine ⟨a, ?_⟩
    show (QuotientAddGroup.mk (GrothendieckAddGroup.of a) : GrothendieckAddGroup Q ⧸ Fgp F) = _
    rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure ⟨f, hf, rfl⟩ : GrothendieckAddGroup.of f ∈ Fgp F), sub_zero]






end Helpers_lem_tzn1_or_face_splitting
