module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.SmoothCentreBlowup
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic

/-!
# Flattening by blowing up (Raynaud–Gruson)

Let `f : X ⟶ Y` be a morphism of varieties over a field `k` and let `U ⊆ Y` be an open subset
over which `f` is flat. Then there is a projective birational morphism `β : Y₁ ⟶ Y` from a
variety `Y₁`, an isomorphism over `U`, such that the closure `X₁` of `X ×_Y β⁻¹(U)` in
`X ×_Y Y₁`, with its reduced structure, is flat over `Y₁`.

The morphism `β` is the blow-up of `Y` in an ideal sheaf `I` with `V(I) ∩ U = ∅` along which
the strict transform of `X` is flat (Stacks Project, Tag 081R). Since `X` is integral, the strict
transform, which is the scheme-theoretic closure of the open subscheme of `X ×_Y Y₁` lying over
`Y ∖ V(I)`, is the reduced closure `X₁`.

## Main results

* `exists_flattening_of_flat_morphismRestrict`: flattening by blowing up: for `f ∣_ U` flat there
  is a projective birational `β : Y₁ ⟶ Y`, an isomorphism over `U`, such that the reduced closure
  of `X ×_Y β⁻¹(U)` in `X ×_Y Y₁` is flat over `Y₁`.

## Implementation notes

* `Y` is a variety through its structure morphism `sY` and `X` through `f ≫ sY`; `Y₁` is a
  variety through `β ≫ sY`.
* "Flat over `U`" is `Flat (f ∣_ U)` and "an isomorphism over `U`" is `IsIso (β ∣_ U)`.
  Projectivity is `AlgebraicGeometry.IsProjective` and birationality is
  `Mori.IsBirationalMorphism`.
* `X ×_Y β⁻¹(U)` is the open `pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U` of `pullback f β`, and `X₁` is the
  closed subscheme cut out by the vanishing ideal of its closure; the morphism `X₁ ⟶ Y₁` is its
  inclusion followed by the second projection.
* The open `U` is not required to be non-empty: for `U = ∅` the identity of `Y` works, `X₁`
  being empty.

## References

* [Stacks Project, Tag 081R](https://stacks.math.columbia.edu/tag/081R)
* [M. Raynaud, L. Gruson, *Critères de platitude et de projectivité*], Théorème 5.2.2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP

/-- **Flattening by blowing up** (Stacks Project, Tag 081R). Let `f : X ⟶ Y` be a morphism of
varieties over `k` (with structure morphisms `f ≫ sY` and `sY`) and `U ⊆ Y` an open subset with
`f ∣_ U` flat. Then there is a projective birational morphism `β : Y₁ ⟶ Y` from a variety `Y₁`,
an isomorphism over `U`, such that the closure of `X ×_Y β⁻¹(U)` in `X ×_Y Y₁`, with its reduced
structure, is flat over `Y₁`. -/
@[mmp "lem_cbf_stacks_flattening"]
public theorem exists_flattening_of_flat_morphismRestrict
    {k : Type u} [Field k] {X Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [IsVariety k sY] [IsVariety k (f ≫ sY)] (U : Y.Opens) (hflat : Flat (f ∣_ U)) :
    ∃ (Y₁ : Scheme.{u}) (β : Y₁ ⟶ Y), IsVariety k (β ≫ sY) ∧ IsProjective β ∧
      Mori.IsBirationalMorphism β ∧ IsIso (β ∣_ U) ∧
      Flat ((Scheme.IdealSheafData.vanishingIdeal
          (Closeds.closure (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U : Set _))).subschemeι ≫
        pullback.snd f β) := by
  have hempty : ∀ {Y₁ : Scheme.{u}} (β : Y₁ ⟶ Y),
      SetLike.coe (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U) = ∅ →
      Flat ((Scheme.IdealSheafData.vanishingIdeal
          (Closeds.closure (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U : Set _))).subschemeι ≫
        pullback.snd f β) := by
    intro Y₁ β h
    have hZ : Closeds.closure (SetLike.coe (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U)) = ⊥ := by
      ext1
      rw [Closeds.coe_closure, h, closure_empty]
      rfl
    rw [hZ]
    have : IsEmpty (Scheme.IdealSheafData.vanishingIdeal (X := pullback f β) ⊥).subscheme :=
      ⟨fun x ↦ by
        have hx := Set.mem_range_self (f := ⇑(Scheme.IdealSheafData.vanishingIdeal
          (X := pullback f β) ⊥).subschemeι) x
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx
        exact hx⟩
    exact (Flat.iff_flat_stalkMap _).mpr fun x ↦ isEmptyElim x
  by_cases hU : (U : Set Y).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    refine ⟨Y, 𝟙 Y, by rw [Category.id_comp]; infer_instance, isProjective_id Y,
      Mori.isBirationalMorphism_of_isIso _, inferInstance, hempty _ ?_⟩
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx' : (𝟙 Y : Y ⟶ Y) (pullback.snd f (𝟙 Y) x) ∈ (U : Set Y) := hx
    rw [hU] at hx'
    exact hx'
  have hXv : IsVariety k (f ≫ sY) := inferInstance
  have : LocallyOfFiniteType (f ≫ sY) := hXv.toLocallyOfFiniteType
  have : QuasiCompact (f ≫ sY) := hXv.toQuasiCompact
  have : IsSeparated (f ≫ sY) := hXv.toIsSeparated
  have : QuasiSeparated (f ≫ sY) := IsSeparated.instQuasiSeparated _
  have hYv : IsVariety k sY := inferInstance
  have : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  have : QuasiCompact sY := hYv.toQuasiCompact
  have : IsSeparated sY := hYv.toIsSeparated
  have : QuasiSeparated sY := IsSeparated.instQuasiSeparated _
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sY
  have : QuasiCompact f := QuasiCompact.of_comp f sY
  have : QuasiSeparated f := QuasiSeparated.of_comp f sY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated sY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsNoetherian Y := ⟨⟩
  have hUc : IsCompact (U : Set Y) := NoetherianSpace.isCompact _
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have H : AffineChartFlatteningCentre f X.unitModule U := by
    refine AffineChartFlatteningCentreUnderSourceHypotheses.of_compactSpace f X.unitModule U hUc
      inferInstance (inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsFiniteType) ?_ ?_
    · exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
        (Scheme.Modules.restrictUnitIso _).symm (Scheme.unitModule_isFinitePresentation _)
    · rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact (isFlatOver_iff_of_moduleIso _ (Scheme.Modules.restrictUnitIso _)).mpr fun z ↦
        (isFlatOverAt_unit_iff_isFlatAt _ z).mpr ((Flat.iff_flat_stalkMap _).mp hflat z)
  obtain ⟨I, -, hdisj, -, hflatST⟩ := exists_isAdmissibleBlowup_flat_strictTransform f U hUc H
  have hI : I ≠ ⊥ := by
    rintro rfl
    obtain ⟨y, hy⟩ := hU
    exact Set.disjoint_left.mp hdisj hy (by simp [Scheme.IdealSheafData.support_bot])
  obtain ⟨hvar, hproj, -⟩ :=
    MMP.Flips.ResolutionInputs.isVariety_blowUp_and_isProjective_and_isBirational sY I hI
  set V : Y.Opens := I.support.compl with hVdef
  have hUV : U ≤ V := fun y hy hyI ↦ Set.disjoint_left.mp hdisj hy hyI
  haveI hisoV : IsIso (blowUpToBase I ∣_ V) := isIso_blowUpToBase_restrict_compl_support I
  have hisoU : IsIso (blowUpToBase I ∣_ U) := by
    have h₁ : IsIso ((blowUpToBase I ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := inferInstance
    have h₂ := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict (blowUpToBase I) V (V.ι ⁻¹ᵁ U))).mp h₁
    rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hUV] at h₂
  have hbir : Mori.IsBirationalMorphism (blowUpToBase I) := by
    have : IsIntegral (blowUp I) := hvar.toIsIntegral
    obtain ⟨y, hy⟩ := hU
    refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (blowUpToBase I)
      (blowUpToBase I ⁻¹ᵁ V) V
      ⟨_, ((asIso (blowUpToBase I ∣_ V)).inv ⟨y, hUV hy⟩).2⟩
      ⟨y, hUV hy⟩ le_rfl ?_
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  refine ⟨blowUp I, blowUpToBase I, hvar, hproj, hbir, hisoU, ?_⟩
  by_cases hW : (SetLike.coe (pullback.snd f (blowUpToBase I) ⁻¹ᵁ blowUpToBase I ⁻¹ᵁ U)).Nonempty
  swap
  · exact hempty _ (Set.not_nonempty_iff_eq_empty.mp hW)
  have hideal : Stacks.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I) =
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure
        (pullback.snd f (blowUpToBase I) ⁻¹ᵁ blowUpToBase I ⁻¹ᵁ U : Set _)) := by
    have : IsIntegral X := hXv.toIsIntegral
    set β := blowUpToBase I with hβ
    set Wc : (pullback f β).Opens := pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ V with hWc
    have hEc : Stacks.StrictTransform.exceptionalComplement f β (exceptionalIdeal I) = Wc := by
      ext x
      change pullback.snd f β x ∉ ((I.comap β).support : Set _) ↔
        β (pullback.snd f β x) ∉ (I.support : Set Y)
      rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
      rfl
    rw [Stacks.StrictTransform.ideal_eq_ker_ι, hEc]
    have hj : IsOpenImmersion (Wc.ι ≫ pullback.fst f β) := by
      have hsq := (isPullback_morphismRestrict (pullback.snd f β) (β ⁻¹ᵁ V)).paste_vert
        (IsPullback.of_hasPullback f β).flip
      have : IsOpenImmersion ((β ⁻¹ᵁ V).ι ≫ β) := by
        rw [← morphismRestrict_ι]
        infer_instance
      exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq this
    have : IsReduced Wc := isReduced_of_isOpenImmersion (Wc.ι ≫ pullback.fst f β)
    have hker : Wc.ι.ker = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Wc : Set _)) := by
      rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot,
        ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
      congr 2
      rw [Closeds.coe_top, Set.image_univ, Scheme.Opens.range_ι]
    rw [hker]
    congr 1
    have hsub : (SetLike.coe (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U)) ⊆ (Wc : Set _) :=
      fun x hx ↦ hUV hx
    obtain ⟨x₀, hx₀⟩ := hW
    have : Nonempty Wc := ⟨⟨x₀, hsub hx₀⟩⟩
    have : IsIntegral Wc := isIntegral_of_isOpenImmersion (Wc.ι ≫ pullback.fst f β)
    have hdense : Dense (Wc.ι ⁻¹' (SetLike.coe (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U))) :=
      ((pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U).isOpen.preimage Wc.ι.continuous).dense
        ⟨⟨x₀, hsub hx₀⟩, hx₀⟩
    ext1
    rw [Closeds.coe_closure, Closeds.coe_closure]
    refine subset_antisymm (closure_minimal (fun y hy ↦ ?_) isClosed_closure) (closure_mono hsub)
    exact map_mem_closure (f := Wc.ι) Wc.ι.continuous (hdense (⟨y, hy⟩ : Wc))
      (fun z hz ↦ hz)
  rw [← hideal]
  exact hflatST

end MMP

end
