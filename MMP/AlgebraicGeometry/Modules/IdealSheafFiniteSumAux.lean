module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_ami_noetherian_finite_sum`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_ami_noetherian_finite_sum` is a card.
-/

@[expose] public section

namespace Helpers_lem_ami_noetherian_finite_sum


lemma exists_finset_iSup_ideal_eq {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    (J : ι → Ideal R) : ∃ s : Finset ι, ⨆ i ∈ s, J i = ⨆ i, J i := by
  obtain ⟨s, hs⟩ := (IsCompactElement.of_wellFoundedGT (⨆ i, J i)).exists_finset_of_le_iSup J le_rfl
  exact ⟨s, le_antisymm (iSup₂_le fun i _ => le_iSup J i) hs⟩

end Helpers_lem_ami_noetherian_finite_sum
