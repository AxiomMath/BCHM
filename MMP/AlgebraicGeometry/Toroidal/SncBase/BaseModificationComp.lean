module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary

/-!
# Composites of base modifications

Base modifications (`IsBaseModification`) of SNC bases over a field are closed under composition:
for SNC bases `(B, D_B)`, `(B'', D'')` and `(B''', D''')` over a field `k`, and base modifications
`β : B'' ⟶ B` and `β' : B''' ⟶ B''`, the composite `β' ≫ β : B''' ⟶ B` is a base modification of
`(B, D_B)` by `(B''', D''')`.

## Main results

* `IsBaseModification.comp`: the composite of two base modifications is a base modification.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/
open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The composite `β ∘ β' : (B''', D''') ⟶ (B, D_B)` of base modifications
`β : (B'', D'') ⟶ (B, D_B)` and `β' : (B''', D''') ⟶ (B'', D'')` is a base modification. -/
@[mmp "lem_tzn1_base_modification_composite"]
public theorem IsBaseModification.comp {k : Type u} [Field k] {B B'' B''' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {sB''' : B''' ⟶ Spec (.of k)}
    {D_B : Mori.Divisor B} {D'' : Mori.Divisor B''} {D''' : Mori.Divisor B'''}
    {β : B'' ⟶ B} {β' : B''' ⟶ B''}
    (hβ : IsBaseModification sB sB'' D_B D'' β)
    (hβ' : IsBaseModification sB'' sB''' D'' D''' β') :
    IsBaseModification sB sB''' D_B D''' (β' ≫ β) := by
  have hvB : IsVariety k sB := hβ.isSNCBase.isVariety
  have hvB'' : IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  have hvB''' : IsVariety k sB''' := hβ'.isSNCBase_source.isVariety
  haveI : IsIntegral B := hvB.toIsIntegral
  haveI : IsIntegral B'' := hvB''.toIsIntegral
  haveI : IsIntegral B''' := hvB'''.toIsIntegral
  haveI : IsSeparated sB := hvB.toIsSeparated
  haveI : QuasiCompact sB := hvB.toQuasiCompact
  haveI : CompactSpace B := (QuasiCompact.compactSpace_of_compactSpace sB)
  haveI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
  set V : B.Opens := ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ with hV
  set V' : B''.Opens := ⟨β' '' (D'''.supp : Set B''')ᶜ, hβ'.isOpen_image_compl_supp⟩ with hV'
  have hVbi : IsIso (β ∣_ V) := hβ.isBiregular
  have hV'bi : IsIso (β' ∣_ V') := hβ'.isBiregular
  have hV'sub : (V' : Set B'') ⊆ (D''.supp : Set B'')ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    exact hz (hβ'.preimage_supp_subset hmem)
  have hV'le : V' ≤ β ⁻¹ᵁ V := fun y hy => ⟨y, hV'sub hy, rfl⟩
  have hinj : ∀ x y : B'', β x ∈ (V : Set B) → β y ∈ (V : Set B) → β x = β y → x = y := by
    intro x y hx hy hxy
    have hg : IsOpenImmersion ((β ⁻¹ᵁ V).ι ≫ β) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have := (((β ⁻¹ᵁ V).ι ≫ β).isOpenEmbedding.injective
      (a₁ := (⟨x, hx⟩ : (β ⁻¹ᵁ V : B''.Opens))) (a₂ := ⟨y, hy⟩) hxy)
    simpa using congrArg Subtype.val this
  have hWeq : ((β' ≫ β) '' (D'''.supp : Set B''')ᶜ) = β '' (V' : Set B'') := by
    show _ = β '' (β' '' _)
    rw [Set.image_image]
    rfl
  have hWopen : IsOpen (β '' (V' : Set B'')) := by
    have hg : IsOpenImmersion ((β ⁻¹ᵁ V).ι ≫ β) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have h1 : β '' (V' : Set B'') = ((β ⁻¹ᵁ V).ι ≫ β) '' ((β ⁻¹ᵁ V).ι ⁻¹' (V' : Set B'')) := by
      ext b
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hV'le hy⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
    rw [h1]
    exact ((β ⁻¹ᵁ V).ι ≫ β).isOpenEmbedding.isOpenMap _
      (V'.2.preimage (β ⁻¹ᵁ V).ι.continuous)
  have hWle : β '' (V' : Set B'') ≤ (V : Set B) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hV'sub hy |> fun h => ⟨y, h, rfl⟩
  have hpre : β ⁻¹' (β '' (V' : Set B'')) ⊆ (V' : Set B'') := by
    rintro x ⟨y, hy, hxy⟩
    have hyV : β y ∈ (V : Set B) := hWle ⟨y, hy, rfl⟩
    rw [← hinj y x hyV (hxy ▸ hyV) hxy]
    exact hy
  refine ⟨hβ.isSNCBase, hβ'.isSNCBase_source, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hβ.comp_eq, hβ'.comp_eq]
  · exact MMP.isProjective_comp hβ'.isGrothendieckProjective hβ.isGrothendieckProjective
  · exact Mori.IsPair.isBirationalMorphism_comp hβ'.isBirationalMorphism hβ.isBirationalMorphism
  · exact fun x hx => hβ'.preimage_supp_subset (hβ.preimage_supp_subset hx)
  · rw [hWeq]; exact hWopen
  · let W : B.Opens := ⟨β '' (V' : Set B''), hWopen⟩
    have hWW : (⟨(β' ≫ β) '' (D'''.supp : Set B''')ᶜ, by rw [hWeq]; exact hWopen⟩ : B.Opens)
        = W := TopologicalSpace.Opens.ext hWeq
    unfold Mori.IsBiregular
    rw [hWW, morphismRestrict_comp]
    have hWV : W ≤ V := hWle
    have hWV' : β ⁻¹ᵁ W ≤ V' := fun x hx => hpre hx
    have h1 : IsIso (β ∣_ W) :=
      Mori.isBiregular_iff_le_biregularLocus.mpr (hWV.trans (Mori.le_biregularLocus hVbi))
    have h2 : IsIso (β' ∣_ β ⁻¹ᵁ W) :=
      Mori.isBiregular_iff_le_biregularLocus.mpr (hWV'.trans (Mori.le_biregularLocus hV'bi))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1

end MMP
