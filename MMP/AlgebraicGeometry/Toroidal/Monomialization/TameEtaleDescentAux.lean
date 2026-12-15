module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
Helpers of card `lem_tzn1_or_algebraization_general_etale_descent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_algebraization_general_etale_descent` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_algebraization_general_etale_descent

universe u

open CategoryTheory AlgebraicGeometry







/-- Under an étale morphism between irreducible schemes, a point lying over the generic point
is the generic point. -/
theorem closure_eq_univ_of_etale {X Y : Scheme.{u}} (π : X ⟶ Y) [Etale π]
    [IrreducibleSpace X] [IrreducibleSpace Y] {s : X}
    (hs : closure ({π.base s} : Set Y) = Set.univ) : closure ({s} : Set X) = Set.univ := by
  haveI : Flat π := inferInstance
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI : UniversallyOpen π := UniversallyOpen.of_flat π
  have hopen : IsOpenMap π.base := π.isOpenMap
  set η := genericPoint X with hηdef
  have hη : closure ({η} : Set X) = Set.univ := (genericPoint_spec X).def
  have hdense : Dense (Set.range π.base) := hopen.isOpen_range.dense ⟨π.base η, η, rfl⟩
  have hπη : closure ({π.base η} : Set Y) = Set.univ := by
    have hsub : Set.range π.base ⊆ closure {π.base η} := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure ({η} : Set X) := by rw [hη]; trivial
      have := image_closure_subset_closure_image π.continuous (s := ({η} : Set X)) ⟨x, hx, rfl⟩
      rwa [Set.image_singleton] at this
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact closure_minimal hsub isClosed_closure
  have heq : π.base s = π.base η := by
    have : Inseparable (π.base s) (π.base η) := by
      rw [inseparable_iff_closure_eq, hs, hπη]
    exact this.eq
  haveI := (π.isDiscrete_preimage_singleton (π.base η)).to_subtype
  have hspec : η ⤳ s := by rw [specializes_iff_mem_closure, hη]; trivial
  let a : (π.base ⁻¹' {π.base η}) := ⟨η, rfl⟩
  let b : (π.base ⁻¹' {π.base η}) := ⟨s, heq⟩
  have hab : a ⤳ b := (Topology.IsInducing.subtypeVal.specializes_iff (x := a) (y := b)).mp hspec
  have hηs : η = s := congrArg Subtype.val hab.eq
  rw [← hηs]
  exact hη

open TopologicalSpace in
/-- The image under an étale morphism of a proper closed subset of a noetherian open of an
irreducible scheme is not dense in an irreducible target. -/
theorem closure_image_ne_univ {X Y : Scheme.{u}} (π : X ⟶ Y) [Etale π]
    [IrreducibleSpace X] [IrreducibleSpace Y] (V : Set X) (hV : IsOpen V) [NoetherianSpace V]
    {Z : Set X} (hZ : IsClosed Z) (hZne : Z ≠ Set.univ) :
    closure (π.base '' (Z ∩ V)) ≠ Set.univ := by
  intro hcl
  haveI : QuasiSober V := hV.isOpenEmbedding_subtypeVal.quasiSober
  have hZV : IsClosed ((Subtype.val : V → X) ⁻¹' Z) := hZ.preimage continuous_subtype_val
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := V) hZV
  have hgen : ∀ t ∈ S, ∃ ξ : V, closure {ξ} = t := fun t ht => by
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober (hSirr t ht) (hScl t ht)
    exact ⟨ξ, hξ.def⟩
  classical
  set F : Finset (Set Y) :=
    hSfin.toFinset.image (fun t => closure (π.base '' (Subtype.val '' t))) with hF
  have hFcl : ∀ z ∈ (F : Set (Set Y)), IsClosed z := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact isClosed_closure
  have hcover : (Set.univ : Set Y) ⊆ ⋃₀ (F : Set (Set Y)) := by
    rw [← hcl]
    refine closure_minimal ?_ (Set.Finite.isClosed_sUnion F.finite_toSet hFcl)
    rintro _ ⟨x, ⟨hxZ, hxV⟩, rfl⟩
    have hx : (⟨x, hxV⟩ : V) ∈ ⋃₀ S := by rw [← hSeq]; exact hxZ
    obtain ⟨t, htS, hxt⟩ := hx
    refine ⟨closure (π.base '' (Subtype.val '' t)), ?_, subset_closure ⟨x, ⟨_, hxt, rfl⟩, rfl⟩⟩
    exact_mod_cast Finset.mem_image.mpr ⟨t, hSfin.mem_toFinset.mpr htS, rfl⟩
  obtain ⟨z, hzF, hz⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ Y)) F (fun z hz => hFcl z hz) hcover
  obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hzF
  have htS' : t ∈ S := hSfin.mem_toFinset.mp htS
  obtain ⟨ξ, hξ⟩ := hgen t htS'
  have hcl1 : closure ({π.base ξ.1} : Set Y) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    refine hz.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [← hξ] at ha
    have hm : Set.MapsTo (fun a : V => π.base a.1) {ξ} {π.base ξ.1} := by
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact Set.mem_singleton _
    have hc : Continuous (fun a : V => π.base a.1) :=
      Continuous.comp (g := π.base) π.continuous continuous_subtype_val
    exact map_mem_closure (f := fun a : V => π.base a.1) hc ha hm
  have hcl2 := closure_eq_univ_of_etale π hcl1
  have hξZ : ξ.1 ∈ Z := by
    have : ξ ∈ (Subtype.val : V → X) ⁻¹' Z := by
      rw [hSeq]; exact ⟨t, htS', hξ ▸ subset_closure rfl⟩
    exact this
  apply hZne
  apply Set.eq_univ_of_univ_subset
  rw [← hcl2]
  exact closure_minimal (Set.singleton_subset_iff.mpr hξZ) hZ

/-- An affine open of a locally noetherian scheme is a noetherian space. -/
theorem noetherianSpace_of_isAffineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (V : X.Opens) (hV : IsAffineOpen V) : TopologicalSpace.NoetherianSpace (V : Set X) := by
  haveI : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  haveI : IsLocallyNoetherian V.toScheme := inferInstance
  haveI : IsNoetherian V.toScheme := {}
  exact (inferInstance : TopologicalSpace.NoetherianSpace V.toScheme)

end Helpers_lem_tzn1_or_algebraization_general_etale_descent
