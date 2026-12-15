module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_base_change_composite`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_composite` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_composite

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





/-- The normalization of `f` in `X` is invariant under replacing `X` by an isomorphic scheme. -/
theorem exists_iso_normalization_of_iso {X₁ X₂ Y : Scheme.{u}} (i : X₁ ≅ X₂) (f : X₂ ⟶ Y)
    (f₁ : X₁ ⟶ Y) (hf : i.hom ≫ f = f₁)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁] [QuasiSeparated f₁] :
    ∃ e : f₁.normalization ≅ f.normalization,
      e.hom ≫ f.fromNormalization = f₁.fromNormalization := by
  subst hf
  have h1 : i.hom ≫ f = (i.hom ≫ f.toNormalization) ≫ f.fromNormalization := by simp
  have h2 : f = (i.inv ≫ (i.hom ≫ f).toNormalization) ≫ (i.hom ≫ f).fromNormalization := by simp
  let e₁ := Scheme.Hom.normalizationDesc (i.hom ≫ f) (i.hom ≫ f.toNormalization)
    f.fromNormalization h1
  let e₂ := Scheme.Hom.normalizationDesc f (i.inv ≫ (i.hom ≫ f).toNormalization)
    (i.hom ≫ f).fromNormalization h2
  have he₁ : e₁ ≫ f.fromNormalization = (i.hom ≫ f).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have he₂ : e₂ ≫ (i.hom ≫ f).fromNormalization = f.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have te₁ : (i.hom ≫ f).toNormalization ≫ e₁ = i.hom ≫ f.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have te₂ : f.toNormalization ≫ e₂ = i.inv ≫ (i.hom ≫ f).toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨e₁, e₂, ?_, ?_⟩, he₁⟩
  · refine Scheme.Hom.normalization.hom_ext (i.hom ≫ f) _ _ (i.hom ≫ f).fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₁, Category.assoc, te₂]; simp
    · rw [Category.assoc, he₂, he₁]
    · simp
  · refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₂, Category.assoc, te₁]; simp
    · rw [Category.assoc, he₁, he₂]
    · simp

/-- Normalizing in `U` over an integral `P' ⟶ P` is the same as normalizing the normalization
over `P'`. -/
theorem exists_iso_normalization_comp {U P' P : Scheme.{u}} (i : U ⟶ P') (π : P' ⟶ P)
    [IsIntegralHom π] [QuasiCompact i] [QuasiSeparated i]
    [QuasiCompact (i ≫ π)] [QuasiSeparated (i ≫ π)] :
    ∃ e : (i ≫ π).normalization ≅ i.normalization,
      e.hom ≫ i.fromNormalization ≫ π = (i ≫ π).fromNormalization := by
  let a := Scheme.Hom.normalizationDesc (i ≫ π) i π rfl
  have ha : a ≫ π = (i ≫ π).fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hta : (i ≫ π).toNormalization ≫ a = i := Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  let φ := Scheme.Hom.normalizationDesc i (i ≫ π).toNormalization a hta.symm
  have hφ : φ ≫ a = i.fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have htφ : i.toNormalization ≫ φ = (i ≫ π).toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  let ψ := Scheme.Hom.normalizationDesc (i ≫ π) i.toNormalization (i.fromNormalization ≫ π)
    (by simp)
  have hψ : ψ ≫ i.fromNormalization ≫ π = (i ≫ π).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have htψ : (i ≫ π).toNormalization ≫ ψ = i.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hψa : ψ ≫ i.fromNormalization = a := by
    refine Scheme.Hom.normalization.hom_ext (i ≫ π) _ _ π ?_ ?_ ?_
    · rw [← Category.assoc, htψ, hta, Scheme.Hom.toNormalization_fromNormalization]
    · simpa using hψ
    · exact ha
  refine ⟨⟨ψ, φ, ?_, ?_⟩, hψ⟩
  · refine Scheme.Hom.normalization.hom_ext (i ≫ π) _ _ (i ≫ π).fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htψ, htφ]; simp
    · rw [Category.assoc]
      calc _ = ψ ≫ φ ≫ a ≫ π := by rw [ha]
        _ = _ := by rw [← Category.assoc φ, hφ, hψ]
    · simp
  · refine Scheme.Hom.normalization.hom_ext i _ _ i.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htφ, htψ]; simp
    · rw [Category.assoc, hψa, hφ]
    · simp

theorem exists_iso_normalization_of_comp_eq {U₂ U P' P : Scheme.{u}} (r : U₂ ≅ U)
    (j : U ⟶ P) (j₂ : U₂ ⟶ P') (π : P' ⟶ P) [IsIntegralHom π] (h : j₂ ≫ π = r.hom ≫ j)
    [QuasiCompact j₂] [QuasiSeparated j₂] [QuasiCompact j] [QuasiSeparated j] :
    ∃ e : j₂.normalization ≅ j.normalization,
      e.hom ≫ j.fromNormalization = j₂.fromNormalization ≫ π := by
  have : QuasiCompact (j₂ ≫ π) := inferInstance
  have : QuasiSeparated (j₂ ≫ π) :=
    MorphismProperty.comp_mem (W := @QuasiSeparated) _ _ ‹_›
      (AlgebraicGeometry.IsSeparated.instQuasiSeparated π)
  obtain ⟨e1, he1⟩ := exists_iso_normalization_comp j₂ π
  obtain ⟨e2, he2⟩ := exists_iso_normalization_of_iso r j (j₂ ≫ π) h.symm
  refine ⟨e1.symm ≪≫ e2, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [he2, ← he1]; simp

theorem isIso_fromNormalization_of_isIso {X Y : Scheme.{u}} (k : X ⟶ Y) [IsIso k]
    [QuasiCompact k] [QuasiSeparated k] : IsIso k.fromNormalization := by
  have h : k.toNormalization ≫ k.fromNormalization = k :=
    Scheme.Hom.toNormalization_fromNormalization k
  have : IsIso k.toNormalization := Scheme.Hom.instIsIsoToNormalizationOfIsIntegralHom k
  have : IsIso (k.toNormalization ≫ k.fromNormalization) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left k.toNormalization _

/-- Normalization is an isomorphism over an open on which the normalized map is an isomorphism. -/
theorem isIso_snd_fromNormalization {X Y O : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j]
    [QuasiSeparated j] (m : O ⟶ Y) [Smooth m] [IsIso (pullback.snd j m)] :
    IsIso (pullback.snd j.fromNormalization m) := by
  haveI : QuasiCompact (pullback.snd j m) := inferInstance
  haveI : QuasiSeparated (pullback.snd j m) := instQuasiSeparatedOfMonoScheme _
  have h : j.normalizationPullback m ≫ pullback.snd _ _ = (pullback.snd j m).fromNormalization :=
    Scheme.Hom.normalizationPullback_snd j m
  have : IsIso (pullback.snd j m).fromNormalization := isIso_fromNormalization_of_isIso _
  have : IsIso (j.normalizationPullback m ≫ pullback.snd _ _) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (j.normalizationPullback m) _

theorem isIso_of_isPullback_comp {C : Type*} [Category C] [HasPullbacks C]
    {A Cc O E T T₀ : C} {ρ : A ⟶ Cc} {m : O ⟶ Cc} {x₀ : T₀ ⟶ A} {y₀ : T₀ ⟶ O}
    (h₀ : IsPullback x₀ y₀ ρ m) [IsIso y₀]
    (c : E ⟶ O) {x : T ⟶ A} {y : T ⟶ E} (h : IsPullback x y ρ (c ≫ m)) : IsIso y := by
  have h' := (IsPullback.of_hasPullback y₀ c).paste_horiz h₀
  let e := h.isoIsPullback _ _ h'
  have he : e.hom ≫ pullback.snd y₀ c = y := h.isoIsPullback_hom_snd _ _ h'
  rw [← he]; infer_instance

end Helpers_lem_tzn1_base_change_composite
