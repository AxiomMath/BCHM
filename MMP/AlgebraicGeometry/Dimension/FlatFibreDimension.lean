module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GenericFlatnessFiberDimension

/-!
# Fibre dimension of a flat morphism of varieties

Let `g : Z ⟶ T` be a flat morphism of varieties over a field `k`. For every point `t ∈ T`, every
irreducible component `C` of the fibre `g⁻¹(t)` has dimension `dim Z - dim T`.

## Main results

* `topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber_of_flat`: every irreducible
  component `C` of a fibre of a flat morphism of varieties `g : Z ⟶ T` satisfies
  `dim C + dim T = dim Z`.

## Implementation notes

The fibre `g⁻¹(t)` is the set-theoretic preimage of `t` with the subspace topology, which is
homeomorphic to the underlying space of the scheme-theoretic fibre
`AlgebraicGeometry.Scheme.Hom.fiber` (`AlgebraicGeometry.Scheme.Hom.fiberHomeo`); dimensions are
topological Krull dimensions. The equality `dim C = dim Z - dim T` is written additively, as
`dim C + dim T = dim Z`, which avoids truncated subtraction in `WithBot ℕ∞`; all three
dimensions are finite. A variety is `AlgebraicGeometry.IsVariety k s` for its structure morphism
`s`, and `g` is a morphism of varieties when `g ≫ sT = sZ`. When `t` is not in the image of `g`
the fibre is empty and has no irreducible components.

The result combines the flat dimension formula
`AlgebraicGeometry.topologicalKrullDimAt_eq_add_of_relativeDimension` (Stacks, Tag 0AFE) with
the open cover of pure relative dimension dense in every fibre,
`AlgebraicGeometry.exists_open_relativeDimension_fiberwise_dense` (Stacks, Tag 054T).

## References

* [Stacks Project, Tag 0AFE](https://stacks.math.columbia.edu/tag/0AFE)
* [Stacks Project, Tag 054T](https://stacks.math.columbia.edu/tag/054T)
-/

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace MMP

/-- **Fibre dimension of a flat morphism of varieties.** If `g : Z ⟶ T` is a flat morphism of
varieties over `k`, then for every point `t` of `T`, every irreducible component `C` of the fibre
`g⁻¹(t)` satisfies `dim C + dim T = dim Z`, that is, `dim C = dim Z - dim T`. -/
@[mmp "lem_cbf_stacks_flat_fibre_dimension"]
public theorem topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber_of_flat
    {k : Type u} [Field k] {Z T : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} {sT : T ⟶ Spec (.of k)}
    [IsVariety k sZ] [IsVariety k sT] (g : Z ⟶ T) (hg : g ≫ sT = sZ) [Flat g] (t : T)
    {C : Set (g ⁻¹' {t})} (hC : C ∈ irreducibleComponents (g ⁻¹' {t})) :
    topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim Z := by
  have : LocallyOfFiniteType (g ≫ sT) := hg ▸ inferInstance
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g sT
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  have : CompactSpace Z := (quasiCompact_iff_compactSpace sZ).mp inferInstance
  have : IsNoetherian Z := ⟨⟩
  have : LocallyOfFinitePresentation g := inferInstance
  have hdimAt : ∀ (X : Scheme.{u}) (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q]
      [IrreducibleSpace X] (x : X), topologicalKrullDimAt X x = topologicalKrullDim X := by
    intro X q _ _ x
    rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k X q x,
      irreducibleComponents_eq_singleton]
    have : {W : Set X | W ∈ ({Set.univ} : Set (Set X)) ∧ x ∈ W} = {Set.univ} := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ x⟩⟩
    rw [this, iSup_singleton]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
  obtain ⟨U, hUdense, hrel⟩ := exists_open_relativeDimension_fiberwise_dense g
  have hpiece : ∀ (d : ℕ) (y : U d),
      (d : WithBot ℕ∞) + topologicalKrullDim T = topologicalKrullDim Z := by
    intro d y
    rw [← hdimAt Z sZ ((U d).ι y), (U d).ι.isOpenEmbedding.topologicalKrullDimAt_eq y,
      topologicalKrullDimAt_eq_add_of_relativeDimension ((U d).ι ≫ g) (hrel d) y,
      hdimAt T sT, add_comm]
  let Φ : g.fiber t ≃ₜ (g ⁻¹' {t} : Set Z) := g.fiberHomeo t
  have : NoetherianSpace (g.fiber t) :=
    noetherianSpace_of_surjective Φ.symm Φ.symm.continuous Φ.symm.surjective
  have := g.locallyOfFiniteType_fiberToSpecResidueField t
  have hC' : Φ ⁻¹' C ∈ irreducibleComponents (g.fiber t) := by
    refine preimage_mem_irreducibleComponents hC Φ.isOpenEmbedding ?_
    obtain ⟨c, hc⟩ := hC.1.nonempty
    exact ⟨c, hc, Φ.surjective c⟩
  have hdimC : topologicalKrullDim (Φ ⁻¹' C) = topologicalKrullDim C := by
    rw [← Φ.image_symm]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Φ.symm.image C).isHomeomorph).symm
  rw [← hdimC]
  suffices h : ∀ D ∈ irreducibleComponents (g.fiber t),
      topologicalKrullDim D + topologicalKrullDim T = topologicalKrullDim Z from h _ hC'
  intro D hD
  have hηD : IsGenericPoint hD.1.genericPoint D :=
    hD.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents D hD)
  obtain ⟨o, ho, hne, hoD⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent D hD
  have hO : IsOpen ((g.fiberι t) ⁻¹' (iSup U : Z.Opens)) :=
    (iSup U).isOpen.preimage (g.fiberι t).continuous
  obtain ⟨y, hyo, hyO⟩ := (hUdense t).inter_open_nonempty o ho hne
  have hηO : hD.1.genericPoint ∈ (g.fiberι t) ⁻¹' (iSup U : Z.Opens) :=
    (hηD.specializes (hoD hyo)).mem_open hO hyO
  have honly : ∀ V ∈ irreducibleComponents (g.fiber t), hD.1.genericPoint ∈ V → V = D := by
    intro V hV hηV
    have hDV : D ⊆ V := hηD ▸ closure_minimal (Set.singleton_subset_iff.mpr hηV)
      (isClosed_of_mem_irreducibleComponents V hV)
    exact (hDV.antisymm (hD.2 hV.1 hDV)).symm
  have hlocal : topologicalKrullDimAt (g.fiber t) hD.1.genericPoint = topologicalKrullDim D := by
    rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents (T.residueField t) (g.fiber t)
      (g.fiberToSpecResidueField t) hD.1.genericPoint]
    refine le_antisymm (iSup_le fun V ↦ iSup_le fun hV ↦ by rw [honly V hV.1 hV.2]) ?_
    exact le_iSup_of_le D (le_iSup_of_le ⟨hD, hηD.mem⟩ le_rfl)
  rw [← hlocal]
  obtain ⟨d, hd⟩ := Opens.mem_iSup.mp hηO
  rw [← Scheme.Hom.topologicalKrullDimAt_fiber_fiberι,
    topologicalKrullDimAt_fiber_eq_of_relativeDimension g (U d) d (hrel d) _ hd]
  exact hpiece d ⟨_, hd⟩

end MMP
