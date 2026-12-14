module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Order.CompletePartialOrder
public import MMP.Attr

/-!
# A sum of ideal sheaves on a Noetherian scheme is a finite sum

Let `X` be a Noetherian scheme and `(𝔞ᵢ)_{i ∈ ι}` a family of quasi-coherent ideal sheaves
of `𝒪_X`. Then there is a finite subset `s ⊆ ι` with `∑_{i ∈ ι} 𝔞ᵢ = ∑_{i ∈ s} 𝔞ᵢ`.

On each of finitely many affine opens `Spec R` covering `X` the sum corresponds to the sum of
the ideals of the Noetherian ring `R`, which is finitely generated; the finitely many indices
needed for the generators on all the opens of the cover give `s`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_finset_biSup_eq_iSup`: on a Noetherian
  scheme, the supremum of any family of ideal sheaves is the supremum of a finite subfamily.

## Implementation notes

Ideal sheaves are Mathlib's `AlgebraicGeometry.Scheme.IdealSheafData`, i.e. quasi-coherent
ideal sheaves, which on a Noetherian scheme are exactly the coherent ones. Their sum is the
lattice supremum `⨆`: by `AlgebraicGeometry.Scheme.IdealSheafData.ideal_iSup` its ideal on
every affine open is the sum of the ideals of the family there.
-/

namespace AlgebraicGeometry.Scheme.IdealSheafData

private lemma exists_finset_iSup_ideal_eq {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    (J : ι → Ideal R) : ∃ s : Finset ι, ⨆ i ∈ s, J i = ⨆ i, J i := by
  obtain ⟨s, hs⟩ := (IsCompactElement.of_wellFoundedGT (⨆ i, J i)).exists_finset_of_le_iSup J le_rfl
  exact ⟨s, le_antisymm (iSup₂_le fun i _ => le_iSup J i) hs⟩

/-- On a Noetherian scheme, the sum (supremum) of an arbitrary family of (quasi-)coherent ideal
sheaves equals the sum over some finite subfamily. -/
@[mmp "lem_ami_noetherian_finite_sum"]
public theorem exists_finset_biSup_eq_iSup {X : Scheme} [IsNoetherian X] {ι : Type*}
    (I : ι → X.IdealSheafData) : ∃ s : Finset ι, ⨆ i ∈ s, I i = ⨆ i, I i := by
  classical
  have hsU : ∀ U : X.affineOpens, ∃ s : Finset ι,
      ⨆ i ∈ s, (I i).ideal U = ⨆ i, (I i).ideal U := fun U =>
    haveI := IsLocallyNoetherian.component_noetherian U
    exists_finset_iSup_ideal_eq fun i => (I i).ideal U
  choose sU hsU using hsU
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.2) (by
      intro x _
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
  refine ⟨T.biUnion sU, le_antisymm (iSup₂_le fun i _ => le_iSup I i) ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun k : T => k.1) ?_ fun k => ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, hk.1⟩, hk.2⟩
  · rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, ← hsU k.1]
    refine iSup₂_le fun i hi => ?_
    exact Scheme.IdealSheafData.ideal_mono
      (le_iSup₂ (f := fun i (_ : i ∈ T.biUnion sU) => I i) i
        (Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩)) _

end AlgebraicGeometry.Scheme.IdealSheafData
