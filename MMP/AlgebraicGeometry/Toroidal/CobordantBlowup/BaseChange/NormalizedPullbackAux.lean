module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_blowup_base_change_normalization`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_blowup_base_change_normalization` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_blowup_base_change_normalization

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The relative normalization of an open immersion is, over the image, the identity: the
square `A ⟶ N`, `A ⟶ A`, `N ⟶ Z`, `A ⟶ Z` is a pullback. -/
theorem isPullback_toNormalization_of_isOpenImmersion {A Z : Scheme.{u}} (j : A ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] :
    haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
    IsPullback (Scheme.Hom.toNormalization j) (𝟙 A) (Scheme.Hom.fromNormalization j) j := by
  haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
  have hs : IsIso (pullback.snd j j) := inferInstance
  have hfs : pullback.fst j j = pullback.snd j j := by
    rw [← cancel_mono j]; exact pullback.condition
  haveI : IsIso (Scheme.Hom.toNormalization (pullback.snd j j)) := inferInstance
  haveI : IsIso (Scheme.Hom.normalizationPullback j j) := inferInstance
  let δ : A ⟶ pullback j j := inv (pullback.snd j j)
  let Ψ : A ⟶ pullback (Scheme.Hom.fromNormalization j) j :=
    δ ≫ Scheme.Hom.toNormalization (pullback.snd j j) ≫ Scheme.Hom.normalizationPullback j j
  have hΨ : IsIso Ψ := by dsimp [Ψ]; infer_instance
  have h1 : Ψ ≫ pullback.snd _ _ = 𝟙 A := by
    simp [Ψ, δ]
  have h2 : Ψ ≫ pullback.fst _ _ = Scheme.Hom.toNormalization j := by
    simp [Ψ, δ, hfs]
  refine IsPullback.of_iso_pullback ⟨by simp⟩ (asIso Ψ) ?_ ?_
  · simpa using h2
  · simpa using h1

theorem isIso_morphismRestrict_of_isPullback {Z N : Scheme.{u}} (U : Z.Opens) (F : N ⟶ Z)
    (a : (U : Scheme) ⟶ N) (h : IsPullback a (𝟙 (U : Scheme)) F U.ι) : IsIso (F ∣_ U) := by
  have he : (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom ≫
      (F ∣_ U) = 𝟙 _ :=
    IsPullback.isoIsPullback_hom_fst _ _ h.flip (isPullback_morphismRestrict F U)
  have : IsIso ((IsPullback.isoIsPullback _ _ h.flip
      (isPullback_morphismRestrict F U)).hom ≫ (F ∣_ U)) := by
    rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left
    (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom _

theorem isIso_fst_morphismRestrict {W B B'' : Scheme.{u}} (f : W ⟶ B) (β : B'' ⟶ B)
    (Vf : B.Opens) [IsIso (β ∣_ Vf)] : IsIso (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) := by
  have R1 := isPullback_morphismRestrict (pullback.fst f β) (f ⁻¹ᵁ Vf)
  have R2 := IsPullback.of_hasPullback f β
  have R3 := isPullback_morphismRestrict β Vf
  have O := R1.flip.paste_horiz R2.flip
  have hc : (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) ≫ (f ∣_ Vf) ≫ Vf.ι =
      ((pullback.fst f β) ⁻¹ᵁ (f ⁻¹ᵁ Vf)).ι ≫ pullback.snd f β ≫ β := by
    simp [pullback.condition]
  let h11 := R3.lift ((pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) ≫ (f ∣_ Vf))
    (((pullback.fst f β) ⁻¹ᵁ (f ⁻¹ᵁ Vf)).ι ≫ pullback.snd f β) hc
  have h1 : h11 ≫ (β ⁻¹ᵁ Vf).ι = ((pullback.fst f β) ⁻¹ᵁ (f ⁻¹ᵁ Vf)).ι ≫ pullback.snd f β :=
    R3.lift_snd _ _ _
  have h2 : h11 ≫ (β ∣_ Vf) = (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) ≫ (f ∣_ Vf) :=
    R3.lift_fst _ _ _
  have O' : IsPullback (h11 ≫ (β ⁻¹ᵁ Vf).ι) (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) β
      ((f ∣_ Vf) ≫ Vf.ι) := by
    rw [h1]; simpa using O
  have := IsPullback.of_right O' h2 R3.flip
  exact IsPullback.isIso_snd_of_isIso this

theorem preimage_eq_of_isIso_morphismRestrict {X Y : Scheme.{u}} (β : X ⟶ Y)
    (V : X.Opens) (Vf : Y.Opens) (hV : (Vf : Set Y) = β '' (V : Set X))
    [IsIso (β ∣_ Vf)] : β ⁻¹ᵁ Vf = V := by
  ext x
  constructor
  · intro hx
    have hx' : β x ∈ (Vf : Set Y) := hx
    rw [hV] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyV : β y ∈ (Vf : Set Y) := by rw [hV]; exact ⟨y, hy, rfl⟩
    have hinj : Function.Injective (β ∣_ Vf) := (β ∣_ Vf).isOpenEmbedding.injective
    have e1 := morphismRestrict_base_coe β Vf ⟨x, hx⟩
    have e2 := morphismRestrict_base_coe β Vf ⟨y, hyV⟩
    have : (⟨x, hx⟩ : (β ⁻¹ᵁ Vf : Scheme)) = ⟨y, show y ∈ β ⁻¹ᵁ Vf from hyV⟩ := by
      apply hinj
      apply Subtype.ext
      exact e1.trans (hyx.symm.trans e2.symm)
    have hxy : x = y := congrArg Subtype.val this
    rw [hxy]; exact hy
  · intro hx
    show β x ∈ (Vf : Set Y)
    rw [hV]; exact ⟨x, hx, rfl⟩

/-- Base change of an isomorphism over an open `Z0` is an isomorphism over its preimage. -/
theorem isIso_morphismRestrict_preimage_of_isPullback {X Z P W : Scheme.{u}}
    {ρ : X ⟶ Z} {νZ : W ⟶ Z} {π : P ⟶ X} {pr : P ⟶ W} (sqP : IsPullback π pr ρ νZ)
    (Z0 : Z.Opens) [IsIso (νZ ∣_ Z0)] : IsIso (π ∣_ (ρ ⁻¹ᵁ Z0)) := by
  have R := isPullback_morphismRestrict νZ Z0
  have O := (isPullback_morphismRestrict π (ρ ⁻¹ᵁ Z0)).flip.paste_horiz sqP.flip
  have hc : (π ∣_ (ρ ⁻¹ᵁ Z0)) ≫ (ρ ∣_ Z0) ≫ Z0.ι =
      (π ⁻¹ᵁ (ρ ⁻¹ᵁ Z0)).ι ≫ pr ≫ νZ := by
    simp [sqP.w]
  let k := R.lift ((π ∣_ (ρ ⁻¹ᵁ Z0)) ≫ (ρ ∣_ Z0)) ((π ⁻¹ᵁ (ρ ⁻¹ᵁ Z0)).ι ≫ pr) hc
  have h1 : k ≫ (νZ ⁻¹ᵁ Z0).ι = (π ⁻¹ᵁ (ρ ⁻¹ᵁ Z0)).ι ≫ pr := R.lift_snd _ _ _
  have h2 : k ≫ (νZ ∣_ Z0) = (π ∣_ (ρ ⁻¹ᵁ Z0)) ≫ (ρ ∣_ Z0) := R.lift_fst _ _ _
  have O' : IsPullback (k ≫ (νZ ⁻¹ᵁ Z0).ι) (π ∣_ (ρ ⁻¹ᵁ Z0)) νZ ((ρ ∣_ Z0) ≫ Z0.ι) := by
    rw [h1]; simpa using O
  exact IsPullback.isIso_snd_of_isIso (IsPullback.of_right O' h2 R.flip)

/-- Core of the comparison of the two normalizations: if `π : P ⟶ X` is integral and an
isomorphism over `X0`, then the normalization of `X` in `X0` is the normalization of `P` in
`π⁻¹(X0)`, via the map `ν' : Y'' ⟶ P` lifting the first normalization map. -/
theorem core_normalization {X P Y'' : Scheme.{u}} (π : P ⟶ X) [IsIntegralHom π]
    (X0 : X.Opens) [QuasiCompact X0.ι] [IsIso (π ∣_ X0)]
    (eY : Y'' ≅ @Scheme.Hom.normalization _ _ X0.ι _ (instQuasiSeparatedOfMonoScheme _))
    (U : P.Opens) (hU : U = π ⁻¹ᵁ X0) :
    ∃ ν' : Y'' ⟶ P, ν' ≫ π = eY.hom ≫
        @Scheme.Hom.fromNormalization _ _ X0.ι _ (instQuasiSeparatedOfMonoScheme _) ∧
      ∃ (_ : QuasiCompact U.ι)
        (e : Y'' ≅ @Scheme.Hom.normalization _ _ U.ι _ (instQuasiSeparatedOfMonoScheme _)),
        e.hom ≫ @Scheme.Hom.fromNormalization _ _ U.ι _ (instQuasiSeparatedOfMonoScheme _) = ν' ∧
        IsIso (ν' ∣_ U) := by
  subst hU
  haveI : QuasiSeparated X0.ι := instQuasiSeparatedOfMonoScheme _
  let a : (X0 : Scheme) ⟶ Y'' := X0.ι.toNormalization ≫ eY.inv
  let νX : Y'' ⟶ X := eY.hom ≫ X0.ι.fromNormalization
  have hpb : IsPullback a (𝟙 _) νX X0.ι := by
    refine (isPullback_toNormalization_of_isOpenImmersion X0.ι).of_iso (Iso.refl _) eY.symm
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [a]
    · simp
    · simp [νX]
    · simp
  have hX : IsIso (νX ∣_ X0) := isIso_morphismRestrict_of_isPullback X0 νX a hpb
  let q : (((π ⁻¹ᵁ X0 : P.Opens)) : Scheme) ⟶ (X0 : Scheme) := π ∣_ X0
  have hqι : q ≫ X0.ι = (π ⁻¹ᵁ X0).ι ≫ π := morphismRestrict_ι π X0
  let t : (X0 : Scheme) ⟶ P := inv q ≫ (π ⁻¹ᵁ X0).ι
  have ht : t ≫ π = X0.ι := by simp [t, ← hqι]
  let ν' : Y'' ⟶ P := eY.hom ≫ X0.ι.normalizationDesc t π ht.symm
  have hν'a : a ≫ ν' = t := by simp [a, ν']
  have hν'π : ν' ≫ π = νX := by simp [ν', νX]
  haveI : IsIntegralHom ν' := by dsimp [ν']; infer_instance
  have hqc : QuasiCompact (π ⁻¹ᵁ X0).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict π X0)
      inferInstance
  haveI := hqc
  haveI : QuasiSeparated (π ⁻¹ᵁ X0).ι := instQuasiSeparatedOfMonoScheme _
  let sN : (X0 : Scheme) ⟶ (π ⁻¹ᵁ X0).ι.normalization := inv q ≫ (π ⁻¹ᵁ X0).ι.toNormalization
  let ψ : (π ⁻¹ᵁ X0).ι.normalization ⟶ X := (π ⁻¹ᵁ X0).ι.fromNormalization ≫ π
  have hsψ : sN ≫ ψ = X0.ι := by simp [sN, ψ, ← hqι]
  let φ : Y'' ⟶ (π ⁻¹ᵁ X0).ι.normalization := eY.hom ≫ X0.ι.normalizationDesc sN ψ hsψ.symm
  let a' : (((π ⁻¹ᵁ X0 : P.Opens)) : Scheme) ⟶ Y'' := q ≫ a
  have ha'ν' : a' ≫ ν' = (π ⁻¹ᵁ X0).ι := by simp [a', hν'a, t]
  let χ : (π ⁻¹ᵁ X0).ι.normalization ⟶ Y'' :=
    (π ⁻¹ᵁ X0).ι.normalizationDesc a' ν' ha'ν'.symm
  have extY : ∀ {T : Scheme.{u}} (u₁ u₂ : Y'' ⟶ T) (g : T ⟶ X) [IsAffineHom g],
      a ≫ u₁ = a ≫ u₂ → u₁ ≫ g = νX → u₂ ≫ g = νX → u₁ = u₂ := by
    intro T u₁ u₂ g _ H h1 h2
    have := Scheme.Hom.normalization.hom_ext X0.ι (eY.inv ≫ u₁) (eY.inv ≫ u₂) g
      (by simpa [a] using H) (by rw [Category.assoc, h1]; simp [νX])
      (by rw [Category.assoc, h2]; simp [νX])
    simpa using congrArg (eY.hom ≫ ·) this
  have hφa : a ≫ φ = sN := by simp [a, φ]
  have hφψ : φ ≫ ψ = νX := by simp [φ, ψ, νX]
  have hF1 : φ ≫ (π ⁻¹ᵁ X0).ι.fromNormalization = ν' := by
    refine extY _ _ π ?_ ?_ ?_
    · rw [← Category.assoc, hφa, hν'a]; simp [sN, t]
    · rw [Category.assoc]; exact hφψ
    · exact hν'π
  have hχ1 : (π ⁻¹ᵁ X0).ι.toNormalization ≫ χ = a' := by simp [χ]
  have hχ2 : χ ≫ ν' = (π ⁻¹ᵁ X0).ι.fromNormalization := by simp [χ]
  haveI : IsAffineHom νX := by dsimp [νX]; infer_instance
  have hφχ : φ ≫ χ = 𝟙 Y'' := by
    refine extY _ _ νX ?_ ?_ ?_
    · rw [← Category.assoc, hφa]; simp [sN, hχ1, a']
    · have : (φ ≫ χ) ≫ νX = φ ≫ ψ := by
        rw [Category.assoc, ← hν'π, ← Category.assoc χ, hχ2]
      exact this.trans hφψ
    · simp
  have hχφ : χ ≫ φ = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext (π ⁻¹ᵁ X0).ι _ _
      (π ⁻¹ᵁ X0).ι.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, hχ1, Category.comp_id]
      show q ≫ a ≫ φ = _
      rw [hφa]; simp [sN]
    · rw [Category.assoc, hF1, hχ2]
    · simp
  refine ⟨ν', hν'π, hqc, ⟨φ, χ, hφχ, hχφ⟩, hF1, ?_⟩
  have h2 : IsIso ((ν' ≫ π) ∣_ X0) := by rw [hν'π]; exact hX
  rw [morphismRestrict_comp] at h2
  haveI : IsIso (ν' ∣_ π ⁻¹ᵁ X0 ≫ π ∣_ X0) := h2
  exact IsIso.of_isIso_comp_right (ν' ∣_ π ⁻¹ᵁ X0) (π ∣_ X0)


end Helpers_lem_tzn1_cb_blowup_base_change_normalization
