module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_tower_invariant_charts`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_tower_invariant_charts` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_tower_invariant_charts

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
attribute [local instance] Hom.group




section Helpers

/-- A homogeneous ideal is the additive span of its homogeneous elements. -/
theorem ideal_subset_closure_homogeneous {R ι : Type*} [CommRing R] [AddCommMonoid ι]
    [DecidableEq ι] (Rχ : ι → AddSubgroup R) (hint : DirectSum.IsInternal Rχ)
    (hmul : ∀ (i j : ι) (a b : R), a ∈ Rχ i → b ∈ Rχ j → a * b ∈ Rχ (i + j))
    (I : Ideal R) (hI : I = Ideal.span (⋃ i, (I : Set R) ∩ (Rχ i : Set R))) :
    (I : Set R) ⊆ AddSubgroup.closure (⋃ i, (I : Set R) ∩ (Rχ i : Set R)) := by
  set H : Set R := ⋃ i, (I : Set R) ∩ (Rχ i : Set R) with hH
  have htop : ⨆ i, (Rχ i).toAddSubmonoid = ⊤ :=
    DirectSum.IsInternal.addSubmonoid_iSup_eq_top (fun i => (Rχ i).toAddSubmonoid) hint
  have key : ∀ r : R, ∀ h ∈ H, r * h ∈ AddSubgroup.closure H := by
    intro r h hh
    have hr : r ∈ ⨆ i, (Rχ i).toAddSubmonoid := by rw [htop]; trivial
    refine AddSubmonoid.iSup_induction (fun i => (Rχ i).toAddSubmonoid)
      (motive := fun r => r * h ∈ AddSubgroup.closure H) hr (fun i x hx => ?_) (by simp)
      (fun x y hx hy => ?_)
    · obtain ⟨j, hhI, hhR⟩ := Set.mem_iUnion.1 hh
      exact AddSubgroup.subset_closure
        (Set.mem_iUnion.2 ⟨i + j, I.mul_mem_left x hhI, hmul i j x h hx hhR⟩)
    · rw [add_mul]; exact add_mem hx hy
  intro g hg
  rw [hI] at hg
  have : g ∈ Ideal.span H := hg
  refine Submodule.span_induction (fun x hx => AddSubgroup.subset_closure hx) (zero_mem _)
    (fun x y _ _ hx hy => add_mem hx hy) (fun a x _ hx => ?_) this
  show a * x ∈ _
  refine AddSubgroup.closure_induction (p := fun x _ => a * x ∈ AddSubgroup.closure H)
    (fun x hx => key a x hx) (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact add_mem hx hy)
    (fun x _ hx => by rw [mul_neg]; exact neg_mem hx) hx







section Torus

attribute [local instance] Hom.group



end Torus

end Helpers

end Helpers_lem_tzn1_qt_tower_invariant_charts
