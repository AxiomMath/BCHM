module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Morphisms.Birational.BiregularLocusCancel
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
Helpers of card `lem_bfm_polyope_e_base`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_polyope_e_base` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_polyope_e_base

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open scoped Pointwise




section SurjectiveCase

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]




end SurjectiveCase



/-- The kernel of a morphism from a reduced scheme is a radical ideal sheaf. -/
theorem ker_radical_of_isReduced {Y U : Scheme.{0}} (h : Y ⟶ U) [IsReduced Y]
    [QuasiCompact h] : (Scheme.Hom.ker h).radical = Scheme.Hom.ker h := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker] at hn ⊢
  have hn' : ((h.app V.1).hom x) ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsReduced.eq_zero _ ⟨n, hn'⟩

/-- A morphism from a reduced scheme whose range lies in the range of a closed immersion factors
through it. -/
theorem exists_lift_of_range_subset {Y U T : Scheme.{0}} (i : T ⟶ U)
    [IsClosedImmersion i] (h : Y ⟶ U) [IsReduced Y] [QuasiCompact h]
    (hr : Set.range h ⊆ Set.range i) : ∃ h' : Y ⟶ T, h' ≫ i = h := by
  have hsupp : (Scheme.Hom.ker h).support ≤ (Scheme.Hom.ker i).support := by
    intro x hx
    have h1 : (x : U) ∈ closure (Set.range h) := by
      rw [← Scheme.Hom.support_ker]; exact hx
    have h2 : IsClosed (Set.range i) := (IsClosedImmersion.isClosedEmbedding i).isClosed_range
    have h3 : (((Scheme.Hom.ker i).support : TopologicalSpace.Closeds U) : Set U) =
        Set.range i := by
      rw [Scheme.Hom.support_ker]; exact h2.closure_eq
    show (x : U) ∈ (((Scheme.Hom.ker i).support : TopologicalSpace.Closeds U) : Set U)
    rw [h3]
    exact closure_minimal hr h2 h1
  have H : Scheme.Hom.ker i ≤ Scheme.Hom.ker h := by
    have := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := Scheme.Hom.ker i)
      (Z := (Scheme.Hom.ker h).support)).1 hsupp
    rwa [Scheme.IdealSheafData.vanishingIdeal_support, ker_radical_of_isReduced] at this
  exact ⟨IsClosedImmersion.lift i h H, IsClosedImmersion.lift_fac i h H⟩


/-- Two rational maps into the source of a finite birational morphism `ν`, whose composites with
`ν ≫ i` (`i` a monomorphism) are the rational map of a dominant `p ≫ i`, are equal. -/
theorem rationalMap_eq_of_compHom_eq_of_isBirationalMorphism
    {X₁ X₂ T S : Scheme.{0}} [IsIntegral X₁] [IsIntegral X₂] [IsIntegral T]
    {ν : X₂ ⟶ T} [IsFinite ν] (hν : IsBirationalMorphism ν) (i : T ⟶ S) [Mono i]
    {p : X₁ ⟶ T} [IsDominant p] {φ φ' : X₁.RationalMap X₂}
    (h : φ.compHom (ν ≫ i) = (p ≫ i).toRationalMap)
    (h' : φ'.compHom (ν ≫ i) = (p ≫ i).toRationalMap) : φ = φ' := by
  obtain ⟨g, rfl⟩ := φ.exists_rep
  obtain ⟨g', rfl⟩ := φ'.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at h h'
  obtain ⟨U, hU, hUl, _hUr, hUe⟩ := h
  obtain ⟨U', hU', hU'l, _hU'r, hU'e⟩ := h'
  have hUl' : U ≤ g.domain := hUl
  have hU'l' : U' ≤ g'.domain := hU'l
  have hUe' : X₁.homOfLE hUl' ≫ g.hom ≫ ν = U.ι ≫ p := by
    rw [← cancel_mono i]
    change X₁.homOfLE hUl' ≫ g.hom ≫ ν ≫ i =
      X₁.homOfLE (le_top : U ≤ ⊤) ≫ X₁.topIso.hom ≫ (p ≫ i) at hUe
    rw [Category.assoc, Category.assoc, Category.assoc]
    rw [hUe, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have hU'e' : X₁.homOfLE hU'l' ≫ g'.hom ≫ ν = U'.ι ≫ p := by
    rw [← cancel_mono i]
    change X₁.homOfLE hU'l' ≫ g'.hom ≫ ν ≫ i =
      X₁.homOfLE (le_top : U' ≤ ⊤) ≫ X₁.topIso.hom ≫ (p ≫ i) at hU'e
    rw [Category.assoc, Category.assoc, Category.assoc]
    rw [hU'e, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  haveI : Finite (irreducibleComponents T) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents X₂) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V₀, hV₀, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational ν
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hν) (Or.inr inferInstance)
    (Or.inl ⟨inferInstance, inferInstance⟩)
  have hVb : IsBiregular ν V₀ := hiso
  have hV₀le : V₀ ≤ biregularLocus ν := le_biregularLocus hVb
  set W : X₁.Opens := U ⊓ U' ⊓ p ⁻¹ᵁ V₀ with hW
  have hpV : Dense ((p ⁻¹ᵁ V₀ : X₁.Opens) : Set X₁) := by
    have hne : (V₀ : Set T).Nonempty := hV₀.nonempty
    obtain ⟨x, hx⟩ := (Scheme.Hom.denseRange p).exists_mem_open V₀.isOpen hne
    exact (p ⁻¹ᵁ V₀).isOpen.dense ⟨x, hx⟩
  have hdW : Dense (W : Set X₁) :=
    ((hU.inter_of_isOpen_left hU' U.isOpen)).inter_of_isOpen_left hpV (U ⊓ U').isOpen
  have hWU : W ≤ U := fun x hx => hx.1.1
  have hWU' : W ≤ U' := fun x hx => hx.1.2
  have hl : W ≤ g.domain := hWU.trans hUl'
  have hr : W ≤ g'.domain := hWU'.trans hU'l'
  have e₁ : X₁.homOfLE hl ≫ g.hom ≫ ν = W.ι ≫ p := by
    rw [← X₁.homOfLE_homOfLE hWU hUl', Category.assoc, hUe', X₁.homOfLE_ι_assoc]
  have e₂ : X₁.homOfLE hr ≫ g'.hom ≫ ν = W.ι ≫ p := by
    rw [← X₁.homOfLE_homOfLE hWU' hU'l', Category.assoc, hU'e', X₁.homOfLE_ι_assoc]
  have key : X₁.homOfLE hl ≫ g.hom = X₁.homOfLE hr ≫ g'.hom := by
    refine MMP.Mori.eq_of_comp_eq_of_mem_biregularLocus ν
      (h := W.ι ≫ p) (by rw [Category.assoc, e₁]) (by rw [Category.assoc, e₂]) ?_
    intro w
    exact hV₀le w.2.2
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  exact ⟨W, hdW, hl, hr, key⟩




end Helpers_lem_bfm_polyope_e_base
