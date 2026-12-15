module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs

/-!
# Base change of a morphism of schemes along a base modification

Let `β : B'' ⟶ B` be a base modification (`IsBaseModification`) with respect to divisors `D_B` on
`B` and `D''` on `B''`, and write `B° = B'' ∖ D''`. The image `β(B°)` is open in `B`, and `β` maps
`B°` isomorphically onto `β(B°)`. Let `f : W ⟶ B` and `σ : W' ⟶ W` be morphisms of schemes, and
regard `W'` as a `B`-scheme through `f ∘ σ`.

Let `(W'', g, f'')` be a normalized base change (`IsNormalizedBaseChange`) of `f` along `β` with
respect to a closed subscheme `D_W` of `W`: the scheme `W''` is the normalization of `W ×_B B''` in
the preimage of `B°` under the second projection `W ×_B B'' ⟶ B''`, and `g : W'' ⟶ W` and
`f'' : W'' ⟶ B''` are the composites of the normalization map `W'' ⟶ W ×_B B''` with the
projections of `W ×_B B''` to `W` and to `B''`. Let `(Y'', g', f_Y)` be a normalized base change of
`f ∘ σ` along `β` with respect to a closed subscheme `D_W'` of `W'`: the scheme `Y''` is the
normalization of `W' ×_B B''` in the preimage of `B°` under the second projection
`W' ×_B B'' ⟶ B''`, and `g' : Y'' ⟶ W'` and `f_Y : Y'' ⟶ B''` are the composites of the
normalization map `Y'' ⟶ W' ×_B B''` with the projections of `W' ×_B B''` to `W'` and to `B''`.

Put `P = W' ×_W W''`, with second projection `pr_{W''} : P ⟶ W''`, and
`P° = (f'' ∘ pr_{W''})⁻¹(B°)`. Then there is `σ'' : Y'' ⟶ W''` with `g ∘ σ'' = σ ∘ g'` and
`f'' ∘ σ'' = f_Y`, and the morphism `ν' = (g', σ'') : Y'' ⟶ P` is the relative normalization of `P`
in `P°` and is an isomorphism over `P°`. Moreover `g` is an isomorphism over the open `f⁻¹(β(B°))`
of `W`, whose preimage under `g` is `f''⁻¹(B°)`.

## Main results

* `IsNormalizedBaseChange.exists_normalization_pullback`: there is `σ'' : Y'' ⟶ W''` such that
  `(g', σ'') : Y'' ⟶ W' ×_W W''` is the normalization of `W' ×_W W''` in `P°`, and `g` is an
  isomorphism over `f⁻¹(β(B°))`.

## Implementation notes

* Write `j : P° ⟶ P` for the inclusion. That `ν'` is the normalization of `P` in `P°` (`ν'` affine,
  and `ν'_* 𝒪_{Y''}` the integral closure of `𝒪_P` in `j_* 𝒪_{P°}`) is stated as an isomorphism of
  `Y''` with the relative normalization `AlgebraicGeometry.Scheme.Hom.normalization j`, under which
  `ν'` is `AlgebraicGeometry.Scheme.Hom.fromNormalization j`. In `IsNormalizedBaseChange`, `W''`
  and `Y''` are given by isomorphisms with the relative normalizations of the inclusions into
  `W ×_B B''` and `W' ×_B B''` of the preimages of `B°` under the second projections.
  `AlgebraicGeometry.Scheme.Hom.normalization` is defined for a quasi-compact morphism, and
  `IsNormalizedBaseChange.exists_normalization_pullback` asserts that `j` is quasi-compact.
* Being an isomorphism over an open is `Mori.IsBiregular`. The open `f⁻¹(β(B°))` of `W` is
  `W ×_B β(B°)`.
* No condition is placed on `σ`, nor on `D_W` and `D_W'`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The relative normalization of an open immersion is, over the image, the identity: the
square `A ⟶ N`, `A ⟶ A`, `N ⟶ Z`, `A ⟶ Z` is a pullback. -/
private theorem isPullback_toNormalization_of_isOpenImmersion {A Z : Scheme.{u}} (j : A ⟶ Z)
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

private theorem isIso_morphismRestrict_of_isPullback {Z N : Scheme.{u}} (U : Z.Opens) (F : N ⟶ Z)
    (a : (U : Scheme) ⟶ N) (h : IsPullback a (𝟙 (U : Scheme)) F U.ι) : IsIso (F ∣_ U) := by
  have he : (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom ≫
      (F ∣_ U) = 𝟙 _ :=
    IsPullback.isoIsPullback_hom_fst _ _ h.flip (isPullback_morphismRestrict F U)
  have : IsIso ((IsPullback.isoIsPullback _ _ h.flip
      (isPullback_morphismRestrict F U)).hom ≫ (F ∣_ U)) := by
    rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left
    (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom _

private theorem isPullback_comp_normalization_iso {A Z Y : Scheme.{u}} (j : A ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j]
    (e : Y ≅ @Scheme.Hom.normalization _ _ j _ (instQuasiSeparatedOfMonoScheme _)) :
    haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
    IsPullback (Scheme.Hom.toNormalization j ≫ e.inv) (𝟙 A)
      (e.hom ≫ Scheme.Hom.fromNormalization j) j := by
  haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
  refine (isPullback_toNormalization_of_isOpenImmersion j).of_iso (Iso.refl _) e.symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

private theorem preimage_eq_of_isIso_morphismRestrict {X Y : Scheme.{u}} (β : X ⟶ Y)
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
    have : (⟨x, hx⟩ : (β ⁻¹ᵁ Vf : Scheme)) = ⟨y, show y ∈ β ⁻¹ᵁ Vf from hyV⟩ :=
      hinj (Subtype.ext (e1.trans (hyx.symm.trans e2.symm)))
    have hxy : x = y := congrArg Subtype.val this
    rw [hxy]
    exact hy
  · intro hx
    show β x ∈ (Vf : Set Y)
    rw [hV]; exact ⟨x, hx, rfl⟩

/-- Base change of an isomorphism over an open `Z0` is an isomorphism over its preimage. -/
private theorem isIso_morphismRestrict_preimage_of_isPullback {X Z P W : Scheme.{u}}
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

/-- If `π : P ⟶ X` is integral and an isomorphism over `X0`, then the normalization of `X` in `X0`
is the normalization of `P` in `π⁻¹(X0)`, via a map `ν' : Y'' ⟶ P` whose composite with `π` is the
normalization map of `X` in `X0`. -/
private theorem core_normalization {X P Y'' : Scheme.{u}} (π : P ⟶ X) [IsIntegralHom π]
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
  have hpb : IsPullback a (𝟙 _) νX X0.ι := isPullback_comp_normalization_iso X0.ι eY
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

private theorem exists_isPullback_pullback_map {B W W' B'' W'' : Scheme.{u}} (f : W ⟶ B)
    (σ : W' ⟶ W) (β : B'' ⟶ B) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (νZ : W'' ⟶ pullback f β)
    (hg : νZ ≫ pullback.fst f β = g) (hf : νZ ≫ pullback.snd f β = f'') :
    ∃ (ρ : pullback (σ ≫ f) β ⟶ pullback f β) (π : pullback σ g ⟶ pullback (σ ≫ f) β),
      ρ ≫ pullback.snd f β = pullback.snd (σ ≫ f) β ∧
      π ≫ pullback.fst (σ ≫ f) β = pullback.fst σ g ∧
      π ≫ pullback.snd (σ ≫ f) β = pullback.snd σ g ≫ f'' ∧
      IsPullback π (pullback.snd σ g) ρ νZ := by
  have hg2 : g = νZ ≫ pullback.fst f β := hg.symm
  have hf2 : f'' = νZ ≫ pullback.snd f β := hf.symm
  have hgf : g ≫ f = f'' ≫ β := by rw [hg2, hf2]; simp [pullback.condition]
  let ρ : pullback (σ ≫ f) β ⟶ pullback f β :=
    pullback.map (σ ≫ f) β f β σ (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hρ1 : ρ ≫ pullback.fst f β = pullback.fst (σ ≫ f) β ≫ σ := by simp [ρ]
  have hρ2 : ρ ≫ pullback.snd f β = pullback.snd (σ ≫ f) β := by simp [ρ]
  have hcomm : pullback.fst σ g ≫ σ ≫ f = pullback.snd σ g ≫ f'' ≫ β := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hgf]
  let π : pullback σ g ⟶ pullback (σ ≫ f) β :=
    pullback.lift (pullback.fst σ g) (pullback.snd σ g ≫ f'') hcomm
  have hπ1 : π ≫ pullback.fst (σ ≫ f) β = pullback.fst σ g := pullback.lift_fst _ _ _
  have hπ2 : π ≫ pullback.snd (σ ≫ f) β = pullback.snd σ g ≫ f'' := pullback.lift_snd _ _ _
  have sqB : IsPullback ρ (pullback.fst (σ ≫ f) β) (pullback.fst f β) σ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f β) (v₁₃ := β) (h₂₂ := f) ?_ hρ1
      (IsPullback.of_hasPullback f β).flip
    rw [hρ2]; exact (IsPullback.of_hasPullback (σ ≫ f) β).flip
  have hπρ : π ≫ ρ = pullback.snd σ g ≫ νZ := by
    apply pullback.hom_ext
    · have : (pullback.snd σ g ≫ νZ) ≫ pullback.fst f β = pullback.snd σ g ≫ g := by
        rw [Category.assoc, ← hg2]
      rw [this, Category.assoc, hρ1, ← Category.assoc, hπ1, pullback.condition]
    · have : (pullback.snd σ g ≫ νZ) ≫ pullback.snd f β = pullback.snd σ g ≫ f'' := by
        rw [Category.assoc, ← hf2]
      rw [this, Category.assoc, hρ2, hπ2]
  have sqP : IsPullback π (pullback.snd σ g) ρ νZ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (σ ≫ f) β) (v₁₃ := σ)
      (h₂₂ := pullback.fst f β) ?_ hπρ sqB.flip
    rw [hπ1, ← hg2]; exact IsPullback.of_hasPullback σ g
  exact ⟨ρ, π, hρ2, hπ1, hπ2, sqP⟩

/-- The statement of `IsNormalizedBaseChange.exists_normalization_pullback` with the open
`B'' ∖ D''` and its image abstracted to `V` and `Vf`, and the base changes unfolded. -/
private theorem exists_normalization_pullback_aux
    {B W W' B'' W'' Y'' : Scheme.{u}} {f : W ⟶ B} {σ : W' ⟶ W} {β : B'' ⟶ B} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {g' : Y'' ⟶ W'} {fY : Y'' ⟶ B''}
    (V : B''.Opens) (Vf : B.Opens) (hVf : (Vf : Set B) = β '' (V : Set B''))
    [IsIso (β ∣_ Vf)]
    (hqcZ : QuasiCompact (pullback.snd f β ⁻¹ᵁ V).ι)
    (eZ : W'' ≅ @Scheme.Hom.normalization _ _ (pullback.snd f β ⁻¹ᵁ V).ι hqcZ
      (instQuasiSeparatedOfMonoScheme _))
    (hg : eZ.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ V).ι hqcZ
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst f β = g)
    (hf'' : eZ.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ V).ι hqcZ
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd f β = f'')
    (hqcX : QuasiCompact (pullback.snd (σ ≫ f) β ⁻¹ᵁ V).ι)
    (eY : Y'' ≅ @Scheme.Hom.normalization _ _ (pullback.snd (σ ≫ f) β ⁻¹ᵁ V).ι hqcX
      (instQuasiSeparatedOfMonoScheme _))
    (hg' : eY.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd (σ ≫ f) β ⁻¹ᵁ V).ι hqcX
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst (σ ≫ f) β = g')
    (hfY : eY.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd (σ ≫ f) β ⁻¹ᵁ V).ι hqcX
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd (σ ≫ f) β = fY) :
    ∃ (σ'' : Y'' ⟶ W'') (hσ'' : σ'' ≫ g = g' ≫ σ) (_ : σ'' ≫ f'' = fY)
      (_ : QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι)
      (e : Y'' ≅ @Scheme.Hom.normalization _ _
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι _ (instQuasiSeparatedOfMonoScheme _)),
      e.hom ≫ @Scheme.Hom.fromNormalization _ _
          ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι _ (instQuasiSeparatedOfMonoScheme _) =
        pullback.lift g' σ'' hσ''.symm ∧
      Mori.IsBiregular (pullback.lift g' σ'' hσ''.symm)
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V) ∧
      g ⁻¹ᵁ (f ⁻¹ᵁ Vf) = f'' ⁻¹ᵁ V ∧ Mori.IsBiregular g (f ⁻¹ᵁ Vf) := by
  haveI : QuasiSeparated (pullback.snd f β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiSeparated (pullback.snd (σ ≫ f) β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  let νZ : W'' ⟶ pullback f β :=
    eZ.hom ≫ Scheme.Hom.fromNormalization (pullback.snd f β ⁻¹ᵁ V).ι
  let aZ : ((pullback.snd f β ⁻¹ᵁ V : (pullback f β).Opens) : Scheme) ⟶ W'' :=
    Scheme.Hom.toNormalization (pullback.snd f β ⁻¹ᵁ V).ι ≫ eZ.inv
  have hpbZ : IsPullback aZ (𝟙 _) νZ (pullback.snd f β ⁻¹ᵁ V).ι :=
    isPullback_comp_normalization_iso _ eZ
  have hZ : IsIso (νZ ∣_ (pullback.snd f β ⁻¹ᵁ V)) :=
    isIso_morphismRestrict_of_isPullback _ νZ aZ hpbZ
  have hg2 : g = νZ ≫ pullback.fst f β := by rw [← hg]; simp [νZ]
  have hf2 : f'' = νZ ≫ pullback.snd f β := by rw [← hf'']; simp [νZ]
  obtain ⟨ρ, π, hρ2, hπ1, hπ2, sqP⟩ :=
    exists_isPullback_pullback_map f σ β g f'' νZ hg2.symm hf2.symm
  haveI : IsIntegralHom νZ := by dsimp [νZ]; infer_instance
  haveI : IsIntegralHom π :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sqP.flip inferInstance
  have hX0 : ρ ⁻¹ᵁ (pullback.snd f β ⁻¹ᵁ V) = pullback.snd (σ ≫ f) β ⁻¹ᵁ V := by
    show (ρ ≫ pullback.snd f β) ⁻¹ᵁ V = _
    rw [hρ2]
  haveI hπiso : IsIso (π ∣_ (pullback.snd (σ ≫ f) β ⁻¹ᵁ V)) := by
    rw [← hX0]
    haveI := hZ
    exact isIso_morphismRestrict_preimage_of_isPullback sqP _
  have hU : (pullback.snd σ g ≫ f'') ⁻¹ᵁ V = π ⁻¹ᵁ (pullback.snd (σ ≫ f) β ⁻¹ᵁ V) := by
    show (pullback.snd σ g ≫ f'') ⁻¹ᵁ V = (π ≫ pullback.snd (σ ≫ f) β) ⁻¹ᵁ V
    rw [hπ2]
  obtain ⟨ν', hν'π, hqc, e, he, hiso⟩ :=
    core_normalization π (pullback.snd (σ ≫ f) β ⁻¹ᵁ V) eY _ hU
  have hν'fst : ν' ≫ pullback.fst σ g = g' := by
    rw [← hπ1, ← Category.assoc, hν'π]; simpa using hg'
  have hν'snd : ν' ≫ pullback.snd σ g ≫ f'' = fY := by
    rw [← hπ2, ← Category.assoc, hν'π]; simpa using hfY
  have hσ'' : (ν' ≫ pullback.snd σ g) ≫ g = g' ≫ σ := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hν'fst]
  have hlift : pullback.lift g' (ν' ≫ pullback.snd σ g) hσ''.symm = ν' := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hν'fst]
    · rw [pullback.lift_snd]
  have hβpre : β ⁻¹ᵁ Vf = V := preimage_eq_of_isIso_morphismRestrict β V Vf hVf
  have hZ0 : pullback.fst f β ⁻¹ᵁ (f ⁻¹ᵁ Vf) = pullback.snd f β ⁻¹ᵁ V := by
    show (pullback.fst f β ≫ f) ⁻¹ᵁ Vf = pullback.snd f β ⁻¹ᵁ V
    rw [pullback.condition, ← hβpre]
    rfl
  refine ⟨ν' ≫ pullback.snd σ g, hσ'', hν'snd, hqc, e, ?_, ?_, ?_, ?_⟩
  · rw [hlift]; exact he
  · rw [hlift]; exact hiso
  · rw [hg2, hf2]
    show νZ ⁻¹ᵁ (pullback.fst f β ⁻¹ᵁ (f ⁻¹ᵁ Vf)) = νZ ⁻¹ᵁ (pullback.snd f β ⁻¹ᵁ V)
    rw [hZ0]
  · show IsIso (g ∣_ (f ⁻¹ᵁ Vf))
    rw [hg2, morphismRestrict_comp]
    have h1 : IsIso (νZ ∣_ (pullback.fst f β ⁻¹ᵁ (f ⁻¹ᵁ Vf))) := by rw [hZ0]; exact hZ
    have h2 : IsIso (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) :=
      isIso_morphismRestrict_preimage_of_isPullback (IsPullback.of_hasPullback f β) Vf
    exact @IsIso.comp_isIso _ _ _ _ _ (νZ ∣_ (pullback.fst f β ⁻¹ᵁ (f ⁻¹ᵁ Vf)))
      (pullback.fst f β ∣_ (f ⁻¹ᵁ Vf)) h1 h2

/-- **The base change of `W'` maps to the base change of `W`.** Let `β : (B'', D'') ⟶ (B, D_B)` be
a base modification, `f : W ⟶ B`, `σ : W' ⟶ W`, and let `(W'', g, f'')` and `(Y'', g', f_Y)` be the
normalized base changes along `β` of `W` and of the `B`-scheme `W'` (through `f ∘ σ`). Write
`P = W' ×_W W''`, with projection `pr_{W''} : P ⟶ W''`, and `P° = (f'' ∘ pr_{W''})⁻¹(B'' ∖ D'')`.
Then there is `σ'' : Y'' ⟶ W''` with `σ'' ≫ g = g' ≫ σ` and `σ'' ≫ f'' = f_Y` such that
`ν' = (g', σ'') : Y'' ⟶ P` is the relative normalization of `P` in `P°` and an isomorphism over
`P°`; moreover `g` is an isomorphism over `f⁻¹(β(B'' ∖ D''))`, whose preimage under `g` is
`f''⁻¹(B'' ∖ D'')`. -/
@[mmp "lem_tzn1_cb_blowup_base_change_normalization"]
public theorem IsNormalizedBaseChange.exists_normalization_pullback {k : Type u} [Field k]
    {B W W' B'' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {σ : W' ⟶ W} {DW' : W'.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} {g' : Y'' ⟶ W'} {fY : Y'' ⟶ B''} {DY : Y''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hbc' : IsNormalizedBaseChange (σ ≫ f) DW' β D'' g' fY DY) :
    ∃ (σ'' : Y'' ⟶ W'') (hσ'' : σ'' ≫ g = g' ≫ σ) (_ : σ'' ≫ f'' = fY)
      (_ : QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι)
      (e : Y'' ≅ @Scheme.Hom.normalization _ _
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _)),
      e.hom ≫ @Scheme.Hom.fromNormalization _ _
          ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _) =
        pullback.lift g' σ'' hσ''.symm ∧
      Mori.IsBiregular (pullback.lift g' σ'' hσ''.symm)
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl) ∧
      g ⁻¹ᵁ (f ⁻¹ᵁ ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩) =
        f'' ⁻¹ᵁ D''.supp.compl ∧
      Mori.IsBiregular g (f ⁻¹ᵁ ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩) := by
  obtain ⟨hqcZ, eZ, hg, hf'', -⟩ := hbc
  obtain ⟨hqcX, eY, hg', hfY, -⟩ := hbc'
  haveI : IsIso (β ∣_ (⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ : B.Opens)) :=
    hβ.isBiregular
  exact exists_normalization_pullback_aux D''.supp.compl
    ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ rfl hqcZ eZ hg hf'' hqcX eY hg' hfY

end MMP
