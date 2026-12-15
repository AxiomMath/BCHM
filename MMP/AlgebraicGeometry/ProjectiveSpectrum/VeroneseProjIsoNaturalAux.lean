module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.ProjectiveSpace.NoetherNormalization

/-!
Helpers of card `lem_tzn1_qt_proj_projective_veronese_natural`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_proj_projective_veronese_natural` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_proj_projective_veronese_natural

universe u

open CategoryTheory AlgebraicGeometry Stacks.Veronese




theorem val_away_map {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ) (s : A) {e : ℕ}
    (hs : s ∈ 𝒜 e) (z : HomogeneousLocalization.Away 𝒜 s) :
    (HomogeneousLocalization.Away.map φ s z).val =
      IsLocalization.map (Localization.Away (φ s)) (φ : A →+* B)
        (Submonoid.powers_le.2 ⟨1, by simp⟩ :
          Submonoid.powers s ≤ (Submonoid.powers (φ s)).comap (φ : A →+* B)) z.val := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hs z
  rw [HomogeneousLocalization.Away.map_mk]
  simp [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']

theorem awayι_comp_map_of_eq {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {i : ℕ}
    (hi : 0 < i) (s : A) (hs : s ∈ 𝒜 i) (g : B) (hg : g ∈ ℬ i) (hgs : g = f s)
    (hle : Submonoid.powers s ≤ Submonoid.comap f (Submonoid.powers g)) :
    Proj.awayι ℬ g hg hi ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hle)) ≫ Proj.awayι 𝒜 s hs hi := by
  subst hgs
  exact Proj.awayι_comp_map f hf hi s hs

theorem awayι_comp_veroneseProjIso_hom {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ)
    (hd : 0 < d) (f : A) {e : ℕ} (he : 0 < e) (hf : f ∈ 𝒮 e) :
    letI := veroneseGradingGradedRing 𝒮 d hd
    Proj.awayι 𝒮 f hf he ≫ (veroneseProjIso 𝒮 d hd).hom = veroneseChart 𝒮 d hd f he hf := by
  letI := veroneseGradingGradedRing 𝒮 d hd
  have h1 : veroneseChart 𝒮 d hd f he hf ≫ (veroneseProjIso 𝒮 d hd).inv =
      Proj.awayι 𝒮 f hf he := veroneseChart_comp_veroneseProjInv 𝒮 d hd f he hf
  rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Helpers_lem_tzn1_qt_proj_projective_veronese_natural
