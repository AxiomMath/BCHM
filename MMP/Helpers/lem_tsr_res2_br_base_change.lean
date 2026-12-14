module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatPullback

/-!
Helpers of card `lem_tsr_res2_br_base_change`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_br_base_change` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_br_base_change

universe u

open CategoryTheory AlgebraicGeometry

/-- Pasting a cartesian square under a fibre product. -/
theorem exists_iso_pullback_comp_of_isPullback {A B C W P : Scheme.{u}} (t : A ⟶ B)
    (π : B ⟶ C) (c : P ⟶ B) (e : P ⟶ W) (f : W ⟶ C) (hsq : IsPullback c e π f) :
    ∃ β : Limits.pullback t c ≅ Limits.pullback (t ≫ π) f,
      β.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ e := by
  have h2 : IsPullback (Limits.pullback.fst t c) (Limits.pullback.snd t c ≫ e) (t ≫ π) f :=
    ((IsPullback.of_hasPullback t c).flip.paste_horiz hsq.flip).flip
  exact ⟨h2.isoPullback, h2.isoPullback_hom_snd⟩



end Helpers_lem_tsr_res2_br_base_change
