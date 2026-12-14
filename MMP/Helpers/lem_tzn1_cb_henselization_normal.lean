module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Henselian.ArtinApproximation

/-!
Helpers of card `lem_tzn1_cb_henselization_normal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_henselization_normal` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_henselization_normal

universe u v

open IsLocalRing




/-- A local ring has a strict henselization in its own universe, for any separable closure `κ` of
its residue field. -/
theorem exists_isHenselization_of_sepClosure (A : Type u) [CommRing A] [IsLocalRing A]
    (κ : Type u) [Field κ] [Algebra (ResidueField A) κ] [IsSepClosure (ResidueField A) κ] :
    ∃ (H : Type u) (_ : CommRing H) (_ : IsLocalRing H) (_ : Algebra A H),
      IsHenselization A κ H := by
  obtain ⟨Rh, _, _, _, _, -, hind, -, hbij⟩ := IsLocalRing.exists_henselization A
  obtain ⟨Rsh, _, _, _, _, _, _, hhen, -, hind', -, e, he⟩ :=
    IsLocalRing.exists_strictHenselization A Rh hind hbij.2 κ
  exact ⟨Rsh, _, _, _, IsHenselization.of_ind_etale.{u, u, u} hhen hind' ⟨e, he⟩⟩

end Helpers_lem_tzn1_cb_henselization_normal
