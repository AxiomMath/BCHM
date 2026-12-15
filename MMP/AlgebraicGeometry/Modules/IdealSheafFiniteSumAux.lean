module

public import Mathlib
public import MMP.Attr

/-!
A supremum of ideals of a Noetherian ring is a finite supremum, for finite sums of ideal sheaves.
Used in `MMP/AlgebraicGeometry/Modules/IdealSheafFiniteSum.lean`.
-/

@[expose] public section

namespace MMP.IdealSheafFiniteSum


lemma exists_finset_iSup_ideal_eq {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    (J : ι → Ideal R) : ∃ s : Finset ι, ⨆ i ∈ s, J i = ⨆ i, J i := by
  obtain ⟨s, hs⟩ := (IsCompactElement.of_wellFoundedGT (⨆ i, J i)).exists_finset_of_le_iSup J le_rfl
  exact ⟨s, le_antisymm (iSup₂_le fun i _ => le_iSup J i) hs⟩

end MMP.IdealSheafFiniteSum
