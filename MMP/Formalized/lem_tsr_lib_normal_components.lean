module
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct

/-!
# Connected components of a normal locally noetherian scheme

Let `X` be a normal locally noetherian scheme. Then every connected component of `X` is open,
and the open subscheme on it is integral and normal; `X` is the disjoint union (the coproduct)
of these open subschemes. If `X` is noetherian, there are only finitely many of them.

## Main results

* `exists_opens_connectedComponents_isIntegral_of_isNormal`: the decomposition of a normal locally
  noetherian scheme into its integral normal connected components, which are finite in number
  when the scheme is noetherian.

## Implementation notes

The connected components are indexed by the quotient `ConnectedComponents X`; the component
indexed by `c` is the open `U c` whose underlying set is the fibre of
`ConnectedComponents.mk` over `c`. That `X` is the disjoint union of the open subschemes `U c` is
stated as: the morphism `∐ c, U c ⟶ X` induced by the open immersions `U c ⟶ X` is an
isomorphism.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
-/

open AlgebraicGeometry

universe u

namespace MMP

/-- In a normal locally noetherian scheme, the connected component of a point is irreducible
and open. -/
public theorem isIrreducible_connectedComponent_and_isOpen_of_isNormal {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (x : X) :
    IsIrreducible (connectedComponent x) ∧ IsOpen (connectedComponent x) := by
  obtain ⟨ι, Y, -, hI, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).1 inferInstance
  let h : X ≃ₜ (Σ i, Y i) := e.hom.homeomorph.trans (sigmaMk Y).symm
  set p := h x
  set P : Set X := h ⁻¹' Set.range (@Sigma.mk ι (fun i => Y i) p.1) with hP
  have hPc : IsClopen P := isClopen_range_sigmaMk.preimage h.continuous
  have hPirr : IsIrreducible P := by
    have := hI p.1
    have hR : IsIrreducible (Set.range (@Sigma.mk ι (fun i => Y i) p.1)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ continuous_sigmaMk.continuousOn
    rw [hP, ← Homeomorph.image_symm]
    exact hR.image _ h.symm.continuous.continuousOn
  have hxP : x ∈ P := ⟨p.2, rfl⟩
  have hS : connectedComponent x = P := subset_antisymm (hPc.connectedComponent_subset hxP)
    (hPirr.isPreirreducible.isPreconnected.subset_connectedComponent hxP)
  exact ⟨hS ▸ hPirr, hS ▸ hPc.isOpen⟩

/-- A normal locally noetherian scheme `X` is the disjoint union of its connected components,
which are open subschemes that are integral and normal; if `X` is noetherian there are finitely
many of them (Stacks, Tag 033N). -/
@[mmp "lem_tsr_lib_normal_components"]
public theorem exists_opens_connectedComponents_isIntegral_of_isNormal {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] :
    (∃ U : ConnectedComponents X → X.Opens,
      (∀ c, (U c : Set X) = ConnectedComponents.mk ⁻¹' {c}) ∧
      (∀ c, IsIntegral (U c) ∧ IsNormal (U c)) ∧
      CategoryTheory.IsIso (CategoryTheory.Limits.Sigma.desc fun c => (U c).ι)) ∧
    (IsNoetherian X → Finite (ConnectedComponents X)) := by
  have key := isIrreducible_connectedComponent_and_isOpen_of_isNormal (X := X)
  have hopen : ∀ c : ConnectedComponents X, IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set X) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact (key x).2
  let U : ConnectedComponents X → X.Opens := fun c => ⟨_, hopen c⟩
  have hU : ∀ c, (U c : Set X) = ConnectedComponents.mk ⁻¹' {c} := fun _ => rfl
  refine ⟨⟨U, hU, fun c => ?_, ?_⟩, fun _ => ?_⟩
  · have : IsNormal (U c) := isNormal_open (U c)
    refine ⟨?_, this⟩
    have : IrreducibleSpace (U c) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have h := (key x).1
      rw [← connectedComponents_preimage_singleton] at h
      exact isIrreducible_iff_irreducibleSpace.mp h
    have : IsReduced (U c) := isReduced_of_isNormal _
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨isOpenImmersion_sigmaDesc _ _ fun c d hcd => ?_, ⟨fun x => ?_⟩⟩
    · simp only [Function.onFun, Scheme.Opens.range_ι, hU]
      exact Set.disjoint_left.mpr fun x h1 h2 => hcd (h1.symm.trans h2)
    · have hx : x ∈ Set.range (U (ConnectedComponents.mk x)).ι := by
        rw [Scheme.Opens.range_ι, hU]
        rfl
      obtain ⟨y, hy⟩ := hx
      refine ⟨CategoryTheory.Limits.Sigma.ι (fun c => (U c).toScheme) _ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, CategoryTheory.Limits.Sigma.ι_desc, hy]
  · have : DiscreteTopology (ConnectedComponents X) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro c
      exact ConnectedComponents.isQuotientMap_coe.isOpen_preimage.mp (hopen c)
    exact finite_of_compact_of_discrete

end MMP
