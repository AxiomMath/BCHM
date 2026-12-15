module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyNonzeroIdeal
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# The normalized blow-up is birational

Let `X` be a variety over a field `k` and `I ⊆ 𝒪_X` a nonzero ideal sheaf. The normalized
blow-up `π_I : X_I ⟶ X`, the normalization `ν_I : X_I ⟶ Bl_I X` of the blow-up followed by the
blow-up morphism `μ_I : Bl_I X ⟶ X`, is a birational morphism. Indeed `μ_I` is an isomorphism
over the dense open `X ∖ V(I)`, and `ν_I` is an isomorphism over the normal locus of the variety
`Bl_I X`, which is a dense open; so `π_I` is an isomorphism over a dense open of `X`.

## Main results

* `isBirationalMorphism_normalizedBlowUp`: `π_I` is a birational morphism.

## Implementation notes

The ideal sheaf is an `AlgebraicGeometry.Scheme.IdealSheafData`; on the Noetherian scheme `X` every
such sheaf is coherent, so no coherence hypothesis is imposed. In
`isBirationalMorphism_normalizedBlowUp` the hypothesis `hI` is the finiteness condition under which
`normalizedBlowUp` is defined; it holds automatically since `Bl_I X` is Noetherian. The statement
is made over an arbitrary field `k`.

## References

* [Stacks, Tag 035E], [Stacks, Tag 0BFM]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- A proper morphism of integral schemes which is birational in the sense of
`AlgebraicGeometry.IsBirational` is an isomorphism over a dense open of the target, i.e. a
birational morphism of rational maps. -/
private theorem isBirationalMorphism_of_isBirational_of_isProper {Y X : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f]
    (hf : IsBirational f) : Mori.IsBirationalMorphism f := by
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V, hV, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f hf
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  obtain ⟨x, hx⟩ := hV.nonempty
  obtain ⟨y, rfl⟩ := surjective_of_isProper_of_isBirational f hf x
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE f (f ⁻¹ᵁ V) V ⟨y, hx⟩ ⟨_, hx⟩ le_rfl ?_
  rwa [Scheme.Hom.resLE_eq_morphismRestrict]

/-- **The normalized blow-up is birational.** For a variety `f : X ⟶ Spec k` and a nonzero ideal
sheaf `I` on `X`, the normalized blow-up `π_I : X_I ⟶ X` is a birational morphism. -/
@[mmp "lem_tsr_blow_birational"]
public theorem isBirationalMorphism_normalizedBlowUp
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (hX : IsVariety k f)
    (I : X.IdealSheafData) (hI₀ : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    Mori.IsBirationalMorphism (normalizedBlowUp I hI) := by
  obtain ⟨hV, -, hsupp, hiso⟩ :=
    isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase f hX I hI₀
  have : IsIntegral X := hX.toIsIntegral
  have : IsIntegral (blowUp I) := hV.toIsIntegral
  have : LocallyOfFiniteType (blowUpToBase I ≫ f) := hV.toLocallyOfFiniteType
  have : LocallyOfFiniteType f := hX.toLocallyOfFiniteType
  have : IsNoetherian (Spec (CommRingCat.of k)) :=
    isNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I
  haveI : IsVariety k (blowUpToBase I ≫ f) := hV
  have hfin : IsFinite (normalizationOverField k (blowUpToBase I ≫ f)) :=
    isFinite_normalizationOverField k _
  have hint : IsIntegral (normalizationSchemeOverField k (blowUpToBase I ≫ f)) :=
    (isVariety_normalizationOverField k (blowUpToBase I ≫ f)).toIsIntegral
  have hμ : IsBirational (blowUpToBase I) := by
    set U : X.Opens := I.support.compl with hU
    have hUne : (U : Set X).Nonempty := by
      by_contra hne
      apply hsupp
      refine top_unique fun x _ => ?_
      by_contra hx
      exact hne ⟨x, hx⟩
    have hgenX : genericPoint X ∈ U :=
      (genericPoint_specializes hUne.some).mem_open U.isOpen hUne.some_mem
    haveI : Nonempty U := ⟨⟨_, hgenX⟩⟩
    have hpre : ((blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens) : Set (blowUp I)).Nonempty :=
      ⟨((inv (blowUpToBase I ∣_ U)) ⟨_, hgenX⟩).1, ((inv (blowUpToBase I ∣_ U)) ⟨_, hgenX⟩).2⟩
    refine isBirational_of_isIso_morphismRestrict (blowUpToBase I) U hiso ?_ ?_
    · intro x hx
      rw [genericPoints_eq_singleton] at hx
      subst hx
      exact (genericPoint_specializes hpre.some).mem_open (blowUpToBase I ⁻¹ᵁ U).isOpen
        hpre.some_mem
    · intro y hy
      rw [genericPoints_eq_singleton] at hy
      subst hy
      exact hgenX
  have hν : IsBirational (normalizationOverField k (blowUpToBase I ≫ f)) :=
    Scheme.isBirational_normalization _ hI
  have hcomp : IsBirational (normalizationOverField k (blowUpToBase I ≫ f) ≫ blowUpToBase I) :=
    hν.comp hμ
  haveI := hint
  have hνp : IsProper (normalizationOverField k (blowUpToBase I ≫ f)) := inferInstance
  have hcp : IsProper (normalizationOverField k (blowUpToBase I ≫ f) ≫ blowUpToBase I) :=
    MorphismProperty.comp_mem _ _ _ hνp ‹_›
  exact isBirationalMorphism_of_isBirational_of_isProper
    (normalizationOverField k (blowUpToBase I ≫ f) ≫ blowUpToBase I) hcomp

end MMP
