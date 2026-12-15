module
public import MMP.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjVeroneseIso

/-!
# Naturality of the Veronese isomorphism of `Proj`

For an `ℕ`-graded commutative ring `S` and an integer `d ≥ 1` there is a canonical isomorphism
`v_S : Proj S ≅ Proj S^{(d)}` with the `Proj` of the Veronese subring `S^{(d)} = ⨁_k S_{dk}`; on a
standard open `D₊(f)`, `f ∈ S_e` with `e ≥ 1`, it is the spectrum of the isomorphism
`S^{(d)}_{(f^d)} ≅ S_{(f)}`.

Let `φ : S → S'` be a homomorphism of graded rings and `φ^{(d)} : S^{(d)} → S'^{(d)}` its
restriction to the Veronese subrings. If `S'_+ ⊆ φ(S_+) S'` and
`S'^{(d)}_+ ⊆ φ^{(d)}(S^{(d)}_+) S'^{(d)}`, then `φ` and `φ^{(d)}` induce morphisms
`Proj(φ) : Proj S' ⟶ Proj S` and `Proj(φ^{(d)}) : Proj S'^{(d)} ⟶ Proj S^{(d)}`, and these are
intertwined by the Veronese isomorphisms: `v_S ∘ Proj(φ) = Proj(φ^{(d)}) ∘ v_{S'}`.

## Main results

* `Proj.map_comp_veroneseProjIso_hom`: `Proj(φ) ≫ v_S = v_{S'} ≫ Proj(φ^{(d)})`.

## Implementation notes

The Veronese subring is `Stacks.Veronese.veroneseSubring 𝒜 d`, graded by
`Stacks.Veronese.veroneseGrading 𝒜 d` (degree `k` being `S_{kd}`) with the graded ring structure
`Stacks.Veronese.veroneseGradingGradedRing 𝒜 d hd`, and `v_S` is
`Stacks.Veronese.veroneseProjIso 𝒜 d hd`. The induced morphisms are Mathlib's
`AlgebraicGeometry.Proj.map`, whose hypothesis `irrelevant ℬ ≤ (irrelevant 𝒜).map φ` is the
condition `S'_+ ⊆ φ(S_+) S'`.

The restriction `φ^{(d)}` is taken as a graded ring homomorphism of the Veronese subrings together
with the condition that it agrees with `φ` on underlying elements; this condition determines it
uniquely.

## References

* [Stacks Project, Tag 0B5J](https://stacks.math.columbia.edu/tag/0B5J)
-/

open CategoryTheory AlgebraicGeometry Stacks.Veronese

universe u

namespace MMP.Proj

private theorem val_away_map {A B σ τ : Type u} [CommRing A] [SetLike σ A]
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

private theorem awayι_comp_map_of_eq {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {i : ℕ}
    (hi : 0 < i) (s : A) (hs : s ∈ 𝒜 i) (g : B) (hg : g ∈ ℬ i) (hgs : g = f s)
    (hle : Submonoid.powers s ≤ Submonoid.comap f (Submonoid.powers g)) :
    Proj.awayι ℬ g hg hi ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hle)) ≫ Proj.awayι 𝒜 s hs hi := by
  subst hgs
  exact Proj.awayι_comp_map f hf hi s hs

private theorem awayι_comp_veroneseProjIso_hom {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ)
    (hd : 0 < d) (f : A) {e : ℕ} (he : 0 < e) (hf : f ∈ 𝒮 e) :
    letI := veroneseGradingGradedRing 𝒮 d hd
    Proj.awayι 𝒮 f hf he ≫ (veroneseProjIso 𝒮 d hd).hom = veroneseChart 𝒮 d hd f he hf := by
  letI := veroneseGradingGradedRing 𝒮 d hd
  have h1 : veroneseChart 𝒮 d hd f he hf ≫ (veroneseProjIso 𝒮 d hd).inv =
      Proj.awayι 𝒮 f hf he := veroneseChart_comp_veroneseProjInv 𝒮 d hd f he hf
  rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The Veronese isomorphism of `Proj` is natural.** Let `φ : S → S'` be a homomorphism of
`ℕ`-graded commutative rings with `S'_+ ⊆ φ(S_+) S'`, let `d ≥ 1`, and let
`φd : S^{(d)} → S'^{(d)}` be the restriction of `φ` to the Veronese subrings, with
`S'^{(d)}_+ ⊆ φd(S^{(d)}_+) S'^{(d)}`. Then `Proj(φ) ≫ v_S = v_{S'} ≫ Proj(φd)`, where
`v_S : Proj S ≅ Proj S^{(d)}` and `v_{S'} : Proj S' ≅ Proj S'^{(d)}` are the Veronese
isomorphisms. -/
@[mmp "lem_tzn1_qt_proj_projective_veronese_natural"]
public theorem map_comp_veroneseProjIso_hom {S S' σ τ : Type u} [CommRing S] [SetLike σ S]
    [AddSubgroupClass σ S] [CommRing S'] [SetLike τ S'] [AddSubgroupClass τ S']
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} (hd : 0 < d) (φd : veroneseGrading 𝒜 d →+*ᵍ veroneseGrading ℬ d)
    (hφd' : ∀ x : veroneseSubring 𝒜 d, (φd x : S') = φ x) :
    letI := veroneseGradingGradedRing 𝒜 d hd
    letI := veroneseGradingGradedRing ℬ d hd
    ∀ hφd : HomogeneousIdeal.irrelevant (veroneseGrading ℬ d) ≤
        (HomogeneousIdeal.irrelevant (veroneseGrading 𝒜 d)).map φd,
      AlgebraicGeometry.Proj.map φ hφ ≫ (veroneseProjIso 𝒜 d hd).hom =
        (veroneseProjIso ℬ d hd).hom ≫ AlgebraicGeometry.Proj.map φd hφd := by
  intro hφd
  letI := veroneseGradingGradedRing 𝒜 d hd
  letI := veroneseGradingGradedRing ℬ d hd
  have key : ∀ (e : ℕ) (he : 0 < e) (s : S) (hs : s ∈ 𝒜 e),
      Proj.awayι ℬ (φ s) (φ.2 hs) he ≫ Proj.map φ hφ ≫ (veroneseProjIso 𝒜 d hd).hom =
        Proj.awayι ℬ (φ s) (φ.2 hs) he ≫ (veroneseProjIso ℬ d hd).hom ≫ Proj.map φd hφd := by
    intro e he s hs
    have hφs : φ s ∈ ℬ e := φ.2 hs
    rw [← Category.assoc, Proj.awayι_comp_map φ hφ he s hs, Category.assoc,
      awayι_comp_veroneseProjIso_hom 𝒜 d hd s he hs, ← Category.assoc,
      awayι_comp_veroneseProjIso_hom ℬ d hd (φ s) he hφs]
    have hgs : veronesePower ℬ d (φ s) hφs = φd (veronesePower 𝒜 d s hs) := by
      apply Subtype.ext
      rw [hφd']
      simp [veronesePower]
    have hle : Submonoid.powers (veronesePower 𝒜 d s hs) ≤
        Submonoid.comap φd (Submonoid.powers (veronesePower ℬ d (φ s) hφs)) := by
      rw [Submonoid.powers_le]
      exact ⟨1, by simp [hgs]⟩
    dsimp only [veroneseChart]
    rw [Category.assoc, awayι_comp_map_of_eq φd hφd he _ (veronesePower_mem 𝒜 d s hs) _ _ hgs hle]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext x
    obtain ⟨y, rfl⟩ := HomogeneousLocalization.mk_surjective x
    simp [val_veroneseAwayEquiv, veroneseLocalizationMap_mk, HomogeneousLocalization.map_mk]
    rw [val_away_map φ s hs, val_veroneseAwayEquiv, HomogeneousLocalization.val_mk,
      veroneseLocalizationMap_mk]
    simp only [Localization.mk_eq_mk', IsLocalization.map_mk']
    congr 1
    · simp [hφd']
    · apply Subtype.ext
      simp [hφd']
  refine (Proj.mapAffineOpenCover φ hφ).openCover.hom_ext _ _ fun i => ?_
  have hcov := Proj.mapAffineOpenCover_f φ hφ i
  change (Proj.mapAffineOpenCover φ hφ).f i ≫ _ = (Proj.mapAffineOpenCover φ hφ).f i ≫ _
  rw [hcov]
  exact key i.1 i.1.2 i.2.1 i.2.2

end MMP.Proj
