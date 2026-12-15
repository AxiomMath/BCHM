module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.NormalizedPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesModel

/-!
# Rees-algebra charts over a normalized base change

Let `k` be an algebraically closed field of characteristic zero, let `B` be a `k`-scheme with a
divisor `D_B`, and let `f : W ⟶ B` with an ideal sheaf `D_W` on `W` be log smooth over `(B, D_B)`
(`IsLogSmoothOver`). Let `β : (B'', D'') ⟶ (B, D_B)` be a base modification (`IsBaseModification`),
and let `g : W'' ⟶ W`, `f'' : W'' ⟶ B''` be a normalized base change of `W` along `β`
(`IsNormalizedBaseChange`). Let `K^{1/d}` be a toroidal centre (`IsToroidalCentre`) on `W`, let
`σ : W' ⟶ W` be a morphism and `s` a global section of `𝒪_{W'}`. Put `P = W' ×_W W''` and
`P° = (f'' ∘ pr_{W''})⁻¹(B'' ∖ D'')`. Let `Y''` be a scheme with morphisms `g' : Y'' ⟶ W'` and
`σ'' : Y'' ⟶ W''` such that `ν' = (g', σ'') : Y'' ⟶ P` is the relative normalization of `P` in
`P°`.

Fix an affine open `U''` of `W''`, and let `A''` be the Rees algebra of `(K 𝒪_{W''})^{1/d}` over
`U''`, a subalgebra of the Laurent polynomials in `T` over `Γ(W'', U'')`; its exceptional
coordinate is the element with underlying Laurent polynomial `T`. Let
`X_{U''} = Spec A'' ∖ V(A''_{>0} A'')` with projection `σ_X : X_{U''} ⟶ U''`, and
`P_{U''} = W' ×_W U''`. If `ν_X : X_{U''} ⟶ P_{U''}` is finite, lies over `U''`, pulls `s` back to
the exceptional coordinate and is an isomorphism over `P° ∩ P_{U''}`, then there is a unique
isomorphism `λ : X_{U''} ≅ σ''⁻¹(U'')` with `ν' ∘ λ = ν_X`; in particular `σ'' ∘ λ = σ_X` and
`λ^*(g'^* s) = s`.

## Main results

* `IsCobordantBlowup.exists_unique_iso_reesModel_preimage`: the Rees-algebra model `X_{U''}` is
  identified, uniquely over `P_{U''}`, with the preimage `σ''⁻¹(U'')` in the normalization of
  `W' ×_W W''` in its part over `B'' ∖ D''`, compatibly with the projections to `U''` and with the
  exceptional coordinates.

## Implementation notes

* The normalization `ν'` is given by a morphism `σ'' : Y'' ⟶ W''` with `σ'' ≫ g = g' ≫ σ` and
  an isomorphism `e` of `Y''` with the relative normalization
  `AlgebraicGeometry.Scheme.Hom.normalization` of the inclusion of `P°`, under which
  `pullback.lift g' σ''` is the structure morphism. The statement does not require `Y''` to be
  the base change of `W'`, nor `σ` to be a cobordant blow-up; `ν_X` is an arbitrary morphism
  that is finite, lies over `U''`, pulls `s` back to the exceptional coordinate and is an
  isomorphism over `P° ∩ P_{U''}`.
* `ν' ∘ λ = ν_X` is written with the inclusions of the opens:
  `λ ≫ ι_{σ''⁻¹(U'')} ≫ ν' = ν_X ≫ ι_{P_{U''}}`. The projection identity is
  `λ ≫ (σ'' ∣_ U'') = σ_X`, and `λ^*(g'^* s) = s` is stated through the exceptional
  coordinate of `A''`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem irreducibleComponents_finite_of_isNoetherian {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (U : X.Opens) :
    (irreducibleComponents U).Finite := by
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have h := TopologicalSpace.NoetherianSpace.set (U : Set X)
  exact @TopologicalSpace.NoetherianSpace.finite_irreducibleComponents _ _ h

/-- A dense open subset of a noetherian space contains every generic point of an irreducible
component. -/
private theorem mem_of_dense_isOpen_of_mem_genericPoints {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hU : IsOpen U) (hd : Dense U) {x : X}
    (hx : x ∈ genericPoints X) : x ∈ U := by
  by_contra hxU
  have hZU : closure {x} ⊆ Uᶜ :=
    closure_minimal (by simpa using hxU) hU.isClosed_compl
  set C : Set (Set X) := irreducibleComponents X \ {closure {x}} with hC
  have hCfin : C.Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).diff
  have hK : IsClosed (⋃ Z ∈ C, Z) :=
    hCfin.isClosed_biUnion (fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1)
  have hUK : U ⊆ ⋃ Z ∈ C, Z := by
    intro y hy
    refine Set.mem_biUnion (x := irreducibleComponent y)
      ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩ (mem_irreducibleComponent)
    intro h
    have : y ∈ closure {x} := by
      have h2 : irreducibleComponent y = closure {x} := h
      rw [← h2]; exact mem_irreducibleComponent
    exact hZU this hy
  have hall : (⋃ Z ∈ C, Z) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact closure_minimal hUK hK
  have hxK : x ∈ ⋃ Z ∈ C, Z := by rw [hall]; trivial
  obtain ⟨Z', hZ', hxZ'⟩ := Set.mem_iUnion₂.1 hxK
  have hle : closure {x} ⊆ Z' := closure_minimal (by simpa using hxZ')
    (isClosed_of_mem_irreducibleComponents Z' hZ'.1)
  have : closure {x} = Z' := hx.eq_of_le hZ'.1.prop hle
  exact hZ'.2 this.symm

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

/-- The relative normalization of a normal noetherian scheme in a dense open subscheme is the
scheme. -/
private theorem isIso_fromNormalization_of_isNormal_of_dense {X Y : Scheme.{u}} [IsNormal X]
    [AlgebraicGeometry.IsNoetherian X]
    (f : Y ⟶ X) [IsOpenImmersion f] [QuasiCompact f] [IsDominant f] :
    haveI : QuasiSeparated f := instQuasiSeparatedOfMonoScheme _
    IsIso (Scheme.Hom.fromNormalization f) := by
  haveI : QuasiSeparated f := instQuasiSeparatedOfMonoScheme _
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite :=
    fun U _ => irreducibleComponents_finite_of_isNoetherian U
  haveI := Scheme.quasiCompactFromGenericPointResidueFields X hX
  haveI := Scheme.quasiSeparatedFromGenericPointResidueFields X
  have hrange : Set.range X.fromGenericPointResidueFields ⊆ Set.range f := by
    rintro _ ⟨s, rfl⟩
    have h1 := Scheme.mem_genericPoints_fromGenericPointResidueFields X s
    exact mem_of_dense_isOpen_of_mem_genericPoints (U := Set.range f)
      f.isOpenEmbedding.isOpen_range (IsDominant.denseRange (f := f)) h1
  let g0 : X.genericPointResidueSpectrum ⟶ Y :=
    IsOpenImmersion.lift f X.fromGenericPointResidueFields hrange
  have hg0 : g0 ≫ f = X.fromGenericPointResidueFields := IsOpenImmersion.lift_fac _ _ _
  haveI : IsIso (X.normalization hX) := Scheme.isIso_normalization_of_isNormal X hX
  let k0 := Scheme.Hom.normalizationDesc X.fromGenericPointResidueFields
    (g0 ≫ f.toNormalization) f.fromNormalization
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hg0])
  have hk0 : k0 ≫ f.fromNormalization = X.normalization hX :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  let s : X ⟶ f.normalization := inv (X.normalization hX) ≫ k0
  have hs : s ≫ f.fromNormalization = 𝟙 X := by simp [s, hk0]
  have hpb := isPullback_toNormalization_of_isOpenImmersion f
  have hfs : f ≫ s = f.toNormalization := by
    have h1 : hpb.lift (f ≫ s) (𝟙 Y) (by simp [hs]) = 𝟙 Y := by
      have := hpb.lift_snd (f ≫ s) (𝟙 Y) (by simp [hs])
      simpa using this
    have h2 := hpb.lift_fst (f ≫ s) (𝟙 Y) (by simp [hs])
    rw [h1] at h2
    simpa using h2.symm
  have hFs : f.fromNormalization ≫ s = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hfs]; simp
    · rw [Category.assoc, hs]; simp
    · simp
  exact ⟨s, hFs, hs⟩

/-- The abstract form of the identification: an integral morphism `νX : X ⟶ PU` from a normal
noetherian scheme, which is an isomorphism over the part of `PU` over `P0` with dense preimage of
that part, identifies `X` over `PU` with the preimage of `PU` in the normalization of `Z` in `P0`,
and does so uniquely. -/
private theorem exists_unique_iso_preimage_normalization {Z : Scheme.{u}} (P0 PU : Z.Opens)
    [QuasiCompact P0.ι] {X Y : Scheme.{u}} [IsNormal X] [AlgebraicGeometry.IsNoetherian X]
    (νX : X ⟶ PU.toScheme) [IsIntegralHom νX]
    (hiso : IsIso (νX ∣_ (PU.ι ⁻¹ᵁ P0)))
    (hdense : Dense ((νX ⁻¹ᵁ (PU.ι ⁻¹ᵁ P0) : X.Opens) : Set X))
    (ν' : Y ⟶ Z)
    (e : Y ≅ @Scheme.Hom.normalization _ _ P0.ι _ (instQuasiSeparatedOfMonoScheme _))
    (he : e.hom ≫ @Scheme.Hom.fromNormalization _ _ P0.ι _
      (instQuasiSeparatedOfMonoScheme _) = ν')
    (V : Y.Opens) (hV : ν' ⁻¹ᵁ PU = V) :
    ∃ l : X ≅ V.toScheme, l.hom ≫ V.ι ≫ ν' = νX ≫ PU.ι ∧
      ∀ m : X ⟶ V.toScheme, m ≫ V.ι ≫ ν' = νX ≫ PU.ι → m = l.hom := by
  subst hV
  haveI : QuasiSeparated P0.ι := instQuasiSeparatedOfMonoScheme _
  haveI : IsReduced X := isReduced_of_isNormal X
  let S0 : PU.toScheme.Opens := PU.ι ⁻¹ᵁ P0
  let c0 : pullback P0.ι PU.ι ⟶ PU.toScheme := pullback.snd P0.ι PU.ι
  haveI : QuasiCompact c0 := inferInstance
  haveI : QuasiSeparated c0 := instQuasiSeparatedOfMonoScheme _
  haveI : IsOpenImmersion c0 := inferInstance
  have sq2 : IsPullback (PU.ι ∣_ P0) S0.ι P0.ι PU.ι := isPullback_morphismRestrict PU.ι P0
  let isoQ : pullback P0.ι PU.ι ≅ S0.toScheme :=
    IsPullback.isoIsPullback _ _ (IsPullback.of_hasPullback P0.ι PU.ι) sq2
  have hisoQ : isoQ.hom ≫ S0.ι = c0 :=
    IsPullback.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback P0.ι PU.ι) sq2
  let jX : pullback P0.ι PU.ι ⟶ X := isoQ.hom ≫ inv (νX ∣_ S0) ≫ (νX ⁻¹ᵁ S0).ι
  have hjX : jX ≫ νX = c0 := by
    have h1 : (νX ∣_ S0) ≫ S0.ι = (νX ⁻¹ᵁ S0).ι ≫ νX := morphismRestrict_ι νX S0
    simp only [jX, Category.assoc]
    rw [← h1, IsIso.inv_hom_id_assoc, hisoQ]
  haveI : IsOpenImmersion jX := inferInstance
  haveI : IsDominant (νX ⁻¹ᵁ S0).ι :=
    ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hdense⟩
  haveI : IsDominant jX := inferInstance
  haveI : IsLocallyNoetherian X :=
    (inferInstance : AlgebraicGeometry.IsNoetherian X).toIsLocallyNoetherian
  haveI : QuasiCompact jX := inferInstance
  haveI : QuasiSeparated jX := instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.fromNormalization jX) :=
    isIso_fromNormalization_of_isNormal_of_dense jX
  set M := Scheme.Hom.normalization c0 with hM
  let fN : M ⟶ PU.toScheme := Scheme.Hom.fromNormalization c0
  let F' := Scheme.Hom.fromNormalization jX
  let k : M ⟶ X := Scheme.Hom.normalizationDesc c0 jX νX hjX.symm
  have hk : k ≫ νX = fN := Scheme.Hom.normalizationDesc_comp c0 jX νX hjX.symm
  have hk0 : Scheme.Hom.toNormalization c0 ≫ k = jX :=
    Scheme.Hom.toNormalization_normalizationDesc c0 jX νX hjX.symm
  haveI : IsIntegralHom k := inferInstance
  let s0 : Scheme.Hom.normalization jX ⟶ M :=
    Scheme.Hom.normalizationDesc jX (Scheme.Hom.toNormalization c0) k hk0.symm
  have hs0 : s0 ≫ k = F' := Scheme.Hom.normalizationDesc_comp jX _ k hk0.symm
  have hs0' : Scheme.Hom.toNormalization jX ≫ s0 = Scheme.Hom.toNormalization c0 :=
    Scheme.Hom.toNormalization_normalizationDesc jX _ k hk0.symm
  let s : X ⟶ M := inv F' ≫ s0
  have hsk : s ≫ k = 𝟙 X := by simp [s, hs0]
  have hsN : s ≫ fN = νX := by rw [← hk, ← Category.assoc, hsk, Category.id_comp]
  have hjs : jX ≫ s = Scheme.Hom.toNormalization c0 := by
    have : jX = Scheme.Hom.toNormalization jX ≫ F' :=
      (Scheme.Hom.toNormalization_fromNormalization jX).symm
    rw [this]
    simp [s, hs0']
  have hks : k ≫ s = 𝟙 M := by
    refine Scheme.Hom.normalization.hom_ext c0 _ _ fN ?_ ?_ ?_
    · rw [← Category.assoc, hk0, hjs]; exact (Category.comp_id _).symm
    · rw [Category.assoc, hsN, hk]
    · exact Category.id_comp _
  let isoXM : X ≅ M := ⟨s, k, hsk, hks⟩
  have sq0 := isPullback_toNormalization_of_isOpenImmersion c0
  have key : ∀ u : X ⟶ M, u ≫ fN = νX → jX ≫ u = Scheme.Hom.toNormalization c0 := by
    intro u hu
    have hw : (jX ≫ u) ≫ fN = 𝟙 _ ≫ c0 := by rw [Category.assoc, hu, hjX, Category.id_comp]
    have h1 := sq0.lift_snd (jX ≫ u) (𝟙 _) hw
    have h2 := sq0.lift_fst (jX ≫ u) (𝟙 _) hw
    rw [Category.comp_id] at h1
    rw [h1, Category.id_comp] at h2
    exact h2.symm
  haveI : IsSeparated fN := inferInstance
  have uniq : ∀ u₁ u₂ : X ⟶ M, u₁ ≫ fN = νX → u₂ ≫ fN = νX → u₁ = u₂ := by
    intro u₁ u₂ h₁ h₂
    exact ext_of_isDominant_of_isSeparated fN (h₁.trans h₂.symm) jX
      ((key u₁ h₁).trans (key u₂ h₂).symm)
  let F_j := Scheme.Hom.fromNormalization P0.ι
  have sqV : IsPullback (ν' ∣_ PU) (ν' ⁻¹ᵁ PU).ι PU.ι ν' := isPullback_morphismRestrict ν' PU
  have sqV2 : IsPullback (ν' ∣_ PU) ((ν' ⁻¹ᵁ PU).ι ≫ e.hom) PU.ι F_j := by
    refine sqV.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_ <;>
      simp [← he, F_j]
  let ρ := Scheme.Hom.normalizationPullback P0.ι PU.ι
  haveI : IsIso ρ := inferInstance
  have hρ : ρ ≫ pullback.snd F_j PU.ι = fN :=
    Scheme.Hom.normalizationPullback_snd P0.ι PU.ι
  let θ : (ν' ⁻¹ᵁ PU).toScheme ≅ pullback F_j PU.ι := sqV2.flip.isoPullback
  have hθ : θ.hom ≫ pullback.snd F_j PU.ι = ν' ∣_ PU := sqV2.flip.isoPullback_hom_snd
  let τ : (ν' ⁻¹ᵁ PU).toScheme ≅ M := θ ≪≫ (asIso ρ).symm
  have hτ : τ.hom ≫ fN = ν' ∣_ PU := by
    simp only [τ, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← hρ]; simp [hθ]
  let l : X ≅ (ν' ⁻¹ᵁ PU).toScheme := isoXM ≪≫ τ.symm
  have hl : l.hom ≫ ν' ∣_ PU = νX := by
    simp only [l, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← hτ]; simp [isoXM, hsN]
  have hι : (ν' ⁻¹ᵁ PU).ι ≫ ν' = (ν' ∣_ PU) ≫ PU.ι := (morphismRestrict_ι ν' PU).symm
  refine ⟨l, ?_, ?_⟩
  · rw [hι, ← Category.assoc, hl]
  · intro m hm
    rw [hι, ← Category.assoc] at hm
    have hm' : m ≫ ν' ∣_ PU = νX := (cancel_mono PU.ι).1 hm
    have h3 := uniq (m ≫ τ.hom) isoXM.hom (by rw [Category.assoc, hτ, hm']) hsN
    calc m = (m ≫ τ.hom) ≫ τ.inv := by simp
      _ = isoXM.hom ≫ τ.inv := by rw [h3]

/-- **The Rees-algebra model is the preimage in the base change.** Let `g : W'' ⟶ W`,
`f'' : W'' ⟶ B''` be the base change of the log smooth `B`-scheme `(W, D_W, f)` along a base
modification `β`, `K^{1/d}` a centre on `W`, `σ : W' ⟶ W` with `s ∈ Γ(W', ⊤)`, and
`ν' = (g', σ'') : Y'' ⟶ W' ×_W W''` the normalization of `W' ×_W W''` in its part `P°` over
`B'' ∖ D''`. For an affine open `U''` of `W''`, let `X_{U''}` be the complement of the vertex in
the spectrum of the Rees algebra `A''` of `(K 𝒪_{W''})^{1/d}` over `U''`, with projection `σ_X`,
and let `ν_X : X_{U''} ⟶ W' ×_W U''` be finite, with `pr_{W''} ∘ ν_X = σ_X`,
`ν_X^* pr_{W'}^* s = s`, and an isomorphism over `P°`. Then there is a unique isomorphism
`λ : X_{U''} ≅ σ''⁻¹(U'')` with `ν' ∘ λ = ν_X`, and it satisfies `σ'' ∘ λ = σ_X` and
`λ^*(g'^* s) = s`. -/
@[mmp "lem_tzn1_cb_blowup_base_change_identification"]
public theorem IsCobordantBlowup.exists_unique_iso_reesModel_preimage {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W W' B'' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} (s : Γ(W', ⊤))
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''} (hσ'' : σ'' ≫ g = g' ≫ σ)
    [QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι]
    (e : Y'' ≅ @Scheme.Hom.normalization _ _
      ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _))
    (he : e.hom ≫ @Scheme.Hom.fromNormalization _ _
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _) =
      pullback.lift g' σ'' hσ''.symm)
    (U'' : W''.affineOpens) :
    let A := Algebra.adjoin Γ(W'', U'')
      (weightedReesAlgebra (K.comap g) d U'' : Set Γ(W'', U'')[T;T⁻¹])
    let X : (Spec (.of A)).Opens := ⟨((Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv ''
          {x | ↑x ∈ weightedReesVertexIdeal (K.comap g) d U''}))ᶜ,
      (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩
    let σX : X.toScheme ⟶ U''.1.toScheme :=
      X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W'', U'') A)) ≫ U''.2.isoSpec.inv
    let PU : (pullback σ g).Opens := pullback.snd σ g ⁻¹ᵁ U''.1
    let P0 : (pullback σ g).Opens := (pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl
    ∀ (νX : X.toScheme ⟶ PU.toScheme), IsFinite νX →
      νX ≫ (pullback.snd σ g ∣_ U''.1) = σX →
      (∃ x : A, (x : Γ(W'', U'')[T;T⁻¹]) = T 1 ∧
        (νX ≫ PU.ι ≫ pullback.fst σ g).appTop s = X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) →
      Mori.IsBiregular νX (PU.ι ⁻¹ᵁ P0) →
      ∃ l : X.toScheme ≅ (σ'' ⁻¹ᵁ U''.1).toScheme,
        l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ pullback.lift g' σ'' hσ''.symm = νX ≫ PU.ι ∧
        l.hom ≫ (σ'' ∣_ U''.1) = σX ∧
        (∃ x : A, (x : Γ(W'', U'')[T;T⁻¹]) = T 1 ∧
          (l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ g').appTop s =
            X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) ∧
        ∀ m : X.toScheme ≅ (σ'' ⁻¹ᵁ U''.1).toScheme,
          m.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ pullback.lift g' σ'' hσ''.symm = νX ≫ PU.ι → m = l := by
  intro A X σX PU P0 νX hfin hνσ hs hbir
  haveI : IsIntegralHom νX := inferInstance
  obtain ⟨hnorm, hnoeth, hdense⟩ :=
    IsToroidalCentre.isNormal_isNoetherian_dense_reesModel hW hK hβ hbc U''
  haveI : IsNormal X.toScheme := hnorm
  haveI : AlgebraicGeometry.IsNoetherian X.toScheme := hnoeth
  have hd := hdense σ νX hνσ
  have hV : pullback.lift g' σ'' hσ''.symm ⁻¹ᵁ PU = σ'' ⁻¹ᵁ U''.1 := by
    show (pullback.lift g' σ'' hσ''.symm ≫ pullback.snd σ g) ⁻¹ᵁ U''.1 = _
    rw [pullback.lift_snd]
  obtain ⟨l, hl1, hl2⟩ := exists_unique_iso_preimage_normalization P0 PU νX hbir hd
    (pullback.lift g' σ'' hσ''.symm) e he (σ'' ⁻¹ᵁ U''.1) hV
  refine ⟨l, hl1, ?_, ?_, fun m hm => Iso.ext (hl2 m.hom hm)⟩
  · rw [← cancel_mono U''.1.ι, Category.assoc, morphismRestrict_ι]
    calc l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ σ''
        = (l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ pullback.lift g' σ'' hσ''.symm) ≫
            pullback.snd σ g := by simp
      _ = (νX ≫ PU.ι) ≫ pullback.snd σ g := by rw [hl1]
      _ = νX ≫ (pullback.snd σ g ∣_ U''.1) ≫ U''.1.ι := by
          rw [morphismRestrict_ι]; simp [PU]
      _ = σX ≫ U''.1.ι := by rw [← Category.assoc, hνσ]
  · obtain ⟨x, hx1, hx2⟩ := hs
    refine ⟨x, hx1, ?_⟩
    have h1 : l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ g' = νX ≫ PU.ι ≫ pullback.fst σ g := by
      calc l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ g'
          = (l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ pullback.lift g' σ'' hσ''.symm) ≫
              pullback.fst σ g := by simp
        _ = νX ≫ PU.ι ≫ pullback.fst σ g := by rw [hl1]; simp
    rw [h1]
    exact hx2

end MMP
