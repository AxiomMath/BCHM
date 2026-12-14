module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_al_submanifold_base_change`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_submanifold_base_change` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_submanifold_base_change

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The relative normalization of a quasi-compact open immersion `U ⟶ X` is an isomorphism over
`U`. -/
theorem isIso_snd_fromNormalization_opens {X : Scheme.{u}} (U : X.Opens)
    [QuasiCompact U.ι] [QuasiSeparated U.ι] :
    IsIso (pullback.snd (Scheme.Hom.fromNormalization U.ι) U.ι) := by
  haveI : IsIso (pullback.snd U.ι U.ι) := inferInstance
  haveI : QuasiCompact (pullback.snd U.ι U.ι) := inferInstance
  haveI : QuasiSeparated (pullback.snd U.ι U.ι) := instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.toNormalization (pullback.snd U.ι U.ι)) := inferInstance
  haveI h1 : IsIso (Scheme.Hom.fromNormalization (pullback.snd U.ι U.ι)) := by
    have : Scheme.Hom.fromNormalization (pullback.snd U.ι U.ι) =
        inv (Scheme.Hom.toNormalization (pullback.snd U.ι U.ι)) ≫ pullback.snd U.ι U.ι := by
      rw [IsIso.eq_inv_comp, Scheme.Hom.toNormalization_fromNormalization]
    rw [this]; infer_instance
  have h2 := Scheme.Hom.normalizationPullback_snd U.ι U.ι
  haveI : IsIso (U.ι.normalizationPullback U.ι ≫
      pullback.snd (Scheme.Hom.fromNormalization U.ι) U.ι) := by
    rw [h2]; exact h1
  exact IsIso.of_isIso_comp_left (U.ι.normalizationPullback U.ι) _


/-- If `u : V ⟶ Z` is its own relative normalization and `h : Z ⟶ Y` is integral, then `Z` is the
relative normalization of `u ≫ h`. -/
theorem isIso_normalizationDesc_of_isIso_fromNormalization {V Z Y : Scheme.{u}}
    (j : V ⟶ Y) (u : V ⟶ Z) (h : Z ⟶ Y) [IsIntegralHom h]
    [QuasiCompact j] [QuasiSeparated j] [QuasiCompact u] [QuasiSeparated u]
    (hu : u ≫ h = j) [IsIso (Scheme.Hom.fromNormalization u)] :
    IsIso (Scheme.Hom.normalizationDesc j u h hu.symm) := by
  set D := Scheme.Hom.normalizationDesc j u h hu.symm with hD
  have hD1 : Scheme.Hom.toNormalization j ≫ D = u :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hD2 : D ≫ h = Scheme.Hom.fromNormalization j := Scheme.Hom.normalizationDesc_comp _ _ _ _
  haveI : IsIntegralHom (D ≫ h) := by rw [hD2]; infer_instance
  haveI : IsIntegralHom D := IsIntegralHom.of_comp D h
  set E := Scheme.Hom.normalizationDesc u (Scheme.Hom.toNormalization j) D hD1.symm with hE
  have hE1 : Scheme.Hom.toNormalization u ≫ E = Scheme.Hom.toNormalization j :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hE2 : E ≫ D = Scheme.Hom.fromNormalization u := Scheme.Hom.normalizationDesc_comp _ _ _ _
  set F := Scheme.Hom.fromNormalization u with hF
  have hF1 : Scheme.Hom.toNormalization u ≫ F = u := Scheme.Hom.toNormalization_fromNormalization u
  have hu' : u ≫ inv F = Scheme.Hom.toNormalization u := by
    rw [IsIso.comp_inv_eq]; exact hF1.symm
  refine ⟨⟨inv F ≫ E, ?_, ?_⟩⟩
  · refine Scheme.Hom.normalization.hom_ext j _ _ (Scheme.Hom.fromNormalization j) ?_ ?_ ?_
    · rw [← Category.assoc, hD1, ← Category.assoc, hu', hE1]; simp
    · have : E ≫ Scheme.Hom.fromNormalization j = F ≫ h := by rw [← hD2, ← Category.assoc, hE2]
      simp only [Category.assoc]
      rw [this, IsIso.inv_hom_id_assoc, hD2]
    · simp
  · rw [Category.assoc, hE2]; simp


/-- Base change of a restriction over an open `U`, along which the relative normalization is
trivial. -/
theorem isIso_morphismRestrict_of_isPullback {Z XH N X : Scheme.{u}} {h : Z ⟶ XH}
    {σ : Z ⟶ N} {c : XH ⟶ X} {π : N ⟶ X} (hp : IsPullback h σ c π) (U : X.Opens)
    [IsIso (pullback.snd π U.ι)] : IsIso (h ∣_ (c ⁻¹ᵁ U)) := by
  set V := c ⁻¹ᵁ U with hV
  have B := isPullback_morphismRestrict h V
  have hcU : (c ∣_ U) ≫ U.ι = V.ι ≫ c := morphismRestrict_ι c U
  have O : IsPullback ((h ⁻¹ᵁ V).ι ≫ σ) (h ∣_ V) π (V.ι ≫ c) := B.flip.paste_horiz hp.flip
  have R : IsPullback (pullback.fst π U.ι) (pullback.snd π U.ι) π U.ι :=
    IsPullback.of_hasPullback π U.ι
  have hw : ((h ⁻¹ᵁ V).ι ≫ σ) ≫ π = ((h ∣_ V) ≫ (c ∣_ U)) ≫ U.ι := by
    rw [O.w, Category.assoc, hcU]
  let w : (h ⁻¹ᵁ V).toScheme ⟶ pullback π U.ι :=
    pullback.lift ((h ⁻¹ᵁ V).ι ≫ σ) ((h ∣_ V) ≫ (c ∣_ U)) hw
  have L : IsPullback w (h ∣_ V) (pullback.snd π U.ι) (c ∣_ U) := by
    refine IsPullback.of_right (h₁₁ := w) (h₁₂ := pullback.fst π U.ι) (h₂₁ := c ∣_ U)
      (h₂₂ := U.ι) (v₁₁ := h ∣_ V) (v₁₂ := pullback.snd π U.ι) (v₁₃ := π) ?_ ?_ R
    · rw [pullback.lift_fst, hcU]; exact O
    · exact pullback.lift_snd _ _ _
  exact L.isIso_snd_of_isIso

/-- Pulling back along a closed subscheme `H ⊆ W` commutes with the fibre product over `B`. -/
theorem exists_isPullback_map {B W H B'' : Scheme.{u}} (ι : H ⟶ W) (f : W ⟶ B)
    (β : B'' ⟶ B) :
    ∃ c : pullback (ι ≫ f) β ⟶ pullback f β,
      IsPullback (pullback.fst (ι ≫ f) β) c ι (pullback.fst f β) ∧
        c ≫ pullback.snd f β = pullback.snd (ι ≫ f) β := by
  refine ⟨pullback.map (ι ≫ f) β f β ι (𝟙 _) (𝟙 _) (by simp) (by simp), ?_, by simp⟩
  have O : IsPullback (pullback.snd (ι ≫ f) β) (pullback.fst (ι ≫ f) β) β (ι ≫ f) :=
    (IsPullback.of_hasPullback (ι ≫ f) β).flip
  have R : IsPullback (pullback.snd f β) (pullback.fst f β) β f :=
    (IsPullback.of_hasPullback f β).flip
  have := IsPullback.of_right (h₁₁ := pullback.map (ι ≫ f) β f β ι (𝟙 _) (𝟙 _) (by simp) (by simp))
    (h₁₂ := pullback.snd f β) (h₂₁ := ι) (h₂₂ := f) (v₁₁ := pullback.fst (ι ≫ f) β)
    (v₁₂ := pullback.fst f β) (v₁₃ := β) (by simpa using O) (by simp) R
  exact this.flip



end Helpers_lem_tzn1_al_submanifold_base_change
