module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafFlat

/-!
Helpers of card `lem_tzn1_base_change_derivations`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_derivations` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_derivations

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits






theorem isOpen_range_of_etale {X U : Scheme.{u}} (p : U ⟶ X) (hp : Etale p) :
    IsOpen (Set.range p.base) := by
  haveI := hp
  haveI : Flat p := inferInstance
  haveI : LocallyOfFinitePresentation p := inferInstance
  haveI : UniversallyOpen p := UniversallyOpen.of_flat p
  exact (Scheme.Hom.isOpenMap p).isOpen_range

/-- If two ideal sheaves have the same pullback along an étale morphism `p`, they have the same
pullback to the open image of `p`. -/
theorem comap_ι_eq_of_comap_eq {X U : Scheme.{u}} (p : U ⟶ X) [Etale p]
    (O : X.Opens) (hO : (O : Set X) = Set.range p.base) (I J : X.IdealSheafData)
    (h : I.comap p = J.comap p) : I.comap O.ι = J.comap O.ι := by
  have hr : Set.range p.base ⊆ Set.range O.ι.base := by
    rw [Scheme.Opens.range_ι, hO]
  let φ' : U ⟶ O.toScheme := IsOpenImmersion.lift O.ι p hr
  have hφ' : φ' ≫ O.ι = p := IsOpenImmersion.lift_fac _ _ _
  haveI : Flat φ' := by
    have hpb : IsPullback (𝟙 U) φ' p O.ι := by
      refine IsPullback.of_horiz_isIso_mono ⟨?_⟩
      simp [hφ']
    exact MorphismProperty.of_isPullback hpb (inferInstance : Flat p)
  haveI : Surjective φ' := by
    refine ⟨fun y => ?_⟩
    have hy : y.1 ∈ Set.range p.base := hO ▸ y.2
    obtain ⟨u, hu⟩ := hy
    refine ⟨u, Subtype.ext ?_⟩
    rw [← hu, ← hφ']
    rfl
  have h2 : (I.comap O.ι).comap φ' = (J.comap O.ι).comap φ' := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hφ']
    exact h
  rw [← (I.comap O.ι).map_comap_of_flat_of_surjective φ', h2,
    Scheme.IdealSheafData.map_comap_of_flat_of_surjective]

/-- Ideal sheaves whose pullbacks along étale morphisms covering the scheme agree are equal. -/
theorem ext_of_etale_cover {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (p : U ⟶ X), Etale p ∧ x ∈ Set.range p.base ∧
      I.comap p = J.comap p) : I = J := by
  choose U p hp hx hIJ using h
  have hopen : ∀ x, IsOpen (Set.range (p x).base) := fun x =>
    isOpen_range_of_etale (p x) (hp x)
  let O : X → X.Opens := fun x => ⟨Set.range (p x).base, hopen x⟩
  have hOIJ : ∀ x, I.comap (O x).ι = J.comap (O x).ι := fun x =>
    haveI := hp x
    comap_ι_eq_of_comap_eq (p x) (O x) rfl I J (hIJ x)
  have hxO : ∀ x, x ∈ O x := hx
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := Σ x : X, (O x).toScheme.affineOpens)
    (fun i => ⟨(O i.1).ι ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine top_unique fun y _ => ?_
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := (O y).toScheme)
      (x := ⟨y, hxO y⟩) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, ⟨V, hV⟩⟩, ⟨_, hyV, rfl⟩⟩
  · rintro ⟨x, u⟩
    have h1 := congrArg (fun K : (O x).toScheme.IdealSheafData => K.ideal u) (hOIJ x)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h1
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((O x).ι.appIso u).inv).2 h1

end Helpers_lem_tzn1_base_change_derivations
