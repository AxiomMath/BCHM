module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_base_change_strict`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_strict` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_strict

universe u

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace




/-- The relative normalization of an integrally closed domain `R` with fraction ring `K` in a
ring `S` embedded in `K` over `R` is `R` itself. -/
lemma bijective_algebraMap_integralClosure {R S K : Type*} [CommRing R]
    [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [CommRing K] [Algebra R K]
    [IsFractionRing R K] (ψ : S →+* K) (hψ : Function.Injective ψ)
    (hc : ∀ r, ψ (algebraMap R S r) = algebraMap R K r) :
    Function.Bijective (algebraMap R (integralClosure R S)) := by
  constructor
  · intro a b h
    apply IsFractionRing.injective R K
    have := congrArg (fun t : integralClosure R S => ψ t.1) h
    simpa [hc] using this
  · rintro ⟨s, hs⟩
    let φ : S →ₐ[R] K := { ψ with commutes' := hc }
    have hint : IsIntegral R (ψ s) := hs.map φ
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨a, Subtype.ext (hψ ?_)⟩
    simp [hc, ha]



/-- Whether the relative normalization of a quasi-compact quasi-separated morphism `j : Y ⟶ X`
maps isomorphically to `X` only depends on `j` up to an isomorphism of the source. -/
lemma isIso_fromNormalization_of_iso {Y₁ Y₂ X : Scheme.{u}} (j₁ : Y₁ ⟶ X) (j₂ : Y₂ ⟶ X)
    [QuasiCompact j₁] [QuasiSeparated j₁] [QuasiCompact j₂] [QuasiSeparated j₂]
    [IsIso (Scheme.Hom.fromNormalization j₂)] (e : Y₁ ≅ Y₂) (he : e.hom ≫ j₂ = j₁) :
    IsIso (Scheme.Hom.fromNormalization j₁) := by
  have H₁ : j₁ = (e.hom ≫ j₂.toNormalization) ≫ j₂.fromNormalization := by simp [he]
  have H₂ : j₂ = (e.inv ≫ j₁.toNormalization) ≫ j₁.fromNormalization := by
    simp [← he]
  let D := j₁.normalizationDesc (e.hom ≫ j₂.toNormalization) j₂.fromNormalization H₁
  let D' := j₂.normalizationDesc (e.inv ≫ j₁.toNormalization) j₁.fromNormalization H₂
  have hD : D ≫ j₂.fromNormalization = j₁.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hD' : D' ≫ j₁.fromNormalization = j₂.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hDD' : D ≫ D' = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext j₁ _ _ j₁.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc]
      simp
    · rw [Category.assoc, hD', hD]
  have hD'D : D' ≫ D = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext j₂ _ _ j₂.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc]
      simp
    · rw [Category.assoc, hD, hD']
  haveI : IsIso D := ⟨D', hDD', hD'D⟩
  rw [← hD]
  infer_instance


end Helpers_lem_tzn1_base_change_strict
