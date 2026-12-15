module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesChartIdentification
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.NormalizedPullback

/-!
# The torus action on the base change of a cobordant blow-up

Let `σ : W' ⟶ W` be a cobordant blow-up, with exceptional coordinate `s` and action
`a' : 𝔾ₘ × W' ⟶ W'`, of a log smooth `B`-scheme `(W, D_W, f)` along a centre `K^{1/d}`
(`IsCobordantBlowup`), let `β : (B'', D'') ⟶ (B, D_B)` be a base modification and `g : W'' ⟶ W`,
`f'' : W'' ⟶ B''` the base change of `(W, D_W, f)` along `β` (`IsNormalizedBaseChange`). Let
`ν' = (g', σ'') : Y'' ⟶ P = W' ×_W W''` be the relative normalization of `P` in its part `P°` over
`B'' ∖ D''`, as in `IsNormalizedBaseChange.exists_normalization_pullback`.

Then there is an action `a''` of `𝔾ₘ` on `Y''` for which `g'` is equivariant,
`g' ∘ a'' = a' ∘ (id × g')`, and `σ''` is invariant, `σ'' ∘ a'' = σ'' ∘ pr`. It is compatible with
the Rees-algebra models: for an affine open `U''` of `W''`, with `X_{U''}` the complement of the
vertex in the spectrum of the Rees algebra of `(K 𝒪_{W''})^{1/d}` over `U''`, and
`ν_X : X_{U''} ⟶ P_{U''} = W' ×_W U''` an equivariant morphism over `U''`, the isomorphism
`λ : X_{U''} ≅ σ''⁻¹(U'')` with `ν' ∘ λ = ν_X`
(`IsCobordantBlowup.exists_unique_iso_reesModel_preimage`) is `𝔾ₘ`-equivariant.

An action on `Y''` is determined by its composite with `ν'`, since `Y''` is reduced and `ν'` is
separated and an isomorphism over the dense open `ν'⁻¹(P°)`.

## Main results

* `IsCobordantBlowup.exists_modObj_normalization_pullback`: the normalization `Y''` of `W' ×_W W''`
  in its part over `B'' ∖ D''` carries an action of `𝔾ₘ` for which `g'` is equivariant and `σ''`
  invariant, and for which the identifications of the Rees-algebra models `X_{U''}` with the
  preimages `σ''⁻¹(U'')` are equivariant.

## Implementation notes

* Actions are `CategoryTheory.ModObj` structures over `Spec k` for the group scheme
  `𝔾ₘ = Spec k[T, T⁻¹]`, as in `IsCobordantBlowup`; `Y''` is a `k`-scheme through `f'' ∘ σ''`, and
  the equation `g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB''`, needed to view `g'` as a morphism over
  `Spec k`, is part of the conclusion.
* The normalization `ν'` enters as in `IsCobordantBlowup.exists_unique_iso_reesModel_preimage`:
  `σ''` with `σ'' ≫ g = g' ≫ σ` and an isomorphism `e` of `Y''` with the relative normalization of
  the inclusion of `P°`, under which `pullback.lift g' σ''` is the structure morphism.
* The compatibility with the models is stated for every action on `X_{U''}` over `Spec k` (through
  `f'' ∘ σ_X`) for which `σ_X` is invariant and `pr_{W'} ∘ ν_X` is equivariant, and for every
  morphism `ν_X` over `U''`, together with every isomorphism `λ` with `ν' ∘ λ = ν_X`. The grading
  action of `X_{U''}` and the morphism `ν_X` of
  `IsCobordantBlowup.exists_isFinite_reesModel_toPullback` have these properties, and the `λ` of
  `IsCobordantBlowup.exists_unique_iso_reesModel_preimage` is then the only such isomorphism; the
  remaining properties of `ν_X` (finiteness, the exceptional coordinate, the isomorphism over `P°`)
  and the formula for the grading action are not needed for the equivariance of `λ`. The equation
  making `λ` a morphism over `Spec k` is a hypothesis; it follows from `ν' ∘ λ = ν_X` and
  `pr_{W''} ∘ ν_X = σ_X`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-! ### Uniqueness of morphisms into the normalization -/

/-- Two morphisms from a reduced scheme to a separated one agree if they agree after composing with
a separated morphism `ν`, which is an isomorphism over an open `P0`, and the preimage of `P0` is
dense. -/
private theorem ext_of_dense_isIso_restrict {T Y Z : Scheme.{u}} [IsReduced T] (ν : Y ⟶ Z)
    [IsSeparated ν] (P0 : Z.Opens) [IsIso (ν ∣_ P0)] (α₁ α₂ : T ⟶ Y) (h : α₁ ≫ ν = α₂ ≫ ν)
    (hd : Dense (((α₁ ≫ ν) ⁻¹ᵁ P0 : T.Opens) : Set T)) : α₁ = α₂ := by
  let O : T.Opens := (α₁ ≫ ν) ⁻¹ᵁ P0
  let V : Y.Opens := ν ⁻¹ᵁ P0
  have key : ∀ α : T ⟶ Y, α ≫ ν = α₁ ≫ ν → ∃ a : O.toScheme ⟶ V.toScheme,
      a ≫ V.ι = O.ι ≫ α := by
    intro α hα
    have hrange : Set.range (O.ι ≫ α) ⊆ Set.range V.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hx : (O.ι x) ∈ O := x.2
      have hx' : (α₁ ≫ ν) (O.ι x) ∈ P0 := hx
      rw [← hα] at hx'
      exact hx'
    exact ⟨IsOpenImmersion.lift V.ι (O.ι ≫ α) hrange, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨a₁, ha₁⟩ := key α₁ rfl
  obtain ⟨a₂, ha₂⟩ := key α₂ h.symm
  have hm : a₁ = a₂ := by
    rw [← cancel_mono (ν ∣_ P0), ← cancel_mono P0.ι]
    have e1 : (ν ∣_ P0) ≫ P0.ι = V.ι ≫ ν := morphismRestrict_ι ν P0
    simp only [Category.assoc, e1]
    rw [reassoc_of% ha₁, reassoc_of% ha₂, h]
  haveI : IsDominant O.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated ν h O.ι ?_
  rw [← ha₁, ← ha₂, hm]

private theorem isPullback_toNormalization_act {A Z : Scheme.{u}} (j : A ⟶ Z)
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

private theorem isIso_morphismRestrict_act {Z N : Scheme.{u}} (U : Z.Opens) (F : N ⟶ Z)
    (a : (U : Scheme) ⟶ N) (h : IsPullback a (𝟙 (U : Scheme)) F U.ι) : IsIso (F ∣_ U) := by
  have he : (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom ≫
      (F ∣_ U) = 𝟙 _ :=
    IsPullback.isoIsPullback_hom_fst _ _ h.flip (isPullback_morphismRestrict F U)
  have : IsIso ((IsPullback.isoIsPullback _ _ h.flip
      (isPullback_morphismRestrict F U)).hom ≫ (F ∣_ U)) := by
    rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left
    (IsPullback.isoIsPullback _ _ h.flip (isPullback_morphismRestrict F U)).hom _

/-- The structure morphism of the normalization in an open is an isomorphism over that open. -/
private theorem isIso_restrict_normalization_act {Z Y : Scheme.{u}} (P0 : Z.Opens)
    [QuasiCompact P0.ι]
    (e : Y ≅ @Scheme.Hom.normalization _ _ P0.ι _ (instQuasiSeparatedOfMonoScheme _)) :
    IsIso ((e.hom ≫ @Scheme.Hom.fromNormalization _ _ P0.ι _
      (instQuasiSeparatedOfMonoScheme _)) ∣_ P0) := by
  haveI : QuasiSeparated P0.ι := instQuasiSeparatedOfMonoScheme _
  let a : (P0 : Scheme) ⟶ Y := P0.ι.toNormalization ≫ e.inv
  have hpb : IsPullback a (𝟙 _) (e.hom ≫ P0.ι.fromNormalization) P0.ι := by
    refine (isPullback_toNormalization_act P0.ι).of_iso (Iso.refl _) e.symm
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [a]
    · simp
    · simp
    · simp
  exact isIso_morphismRestrict_act P0 _ a hpb

private theorem isSeparated_fromNormalization_act {Z Y : Scheme.{u}} (P0 : Z.Opens)
    [QuasiCompact P0.ι]
    (e : Y ≅ @Scheme.Hom.normalization _ _ P0.ι _ (instQuasiSeparatedOfMonoScheme _)) :
    IsSeparated (e.hom ≫ @Scheme.Hom.fromNormalization _ _ P0.ι _
      (instQuasiSeparatedOfMonoScheme _)) := by
  haveI : QuasiSeparated P0.ι := instQuasiSeparatedOfMonoScheme _
  infer_instance

/-! ### The torus `𝔾ₘ` over a field -/

private theorem isReduced_polynomial_act {R : Type*} [CommRing R] [IsReduced R] :
    IsReduced (Polynomial R) :=
  ⟨fun p hp => Polynomial.ext fun i => by
    simpa using (Polynomial.isNilpotent_iff.mp hp i).eq_zero⟩

private theorem isReduced_laurent_act {R : Type*} [CommRing R] [IsReduced R] :
    IsReduced R[T;T⁻¹] := by
  haveI := isReduced_polynomial_act (R := R)
  refine ⟨fun p hp => ?_⟩
  obtain ⟨n, f, hf⟩ := exists_T_pow p
  have h1 : IsNilpotent (Polynomial.toLaurent f) := by
    rw [hf]; exact (Commute.all p (T n)).isNilpotent_mul_right hp
  have h2 : IsNilpotent f := by
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, Polynomial.toLaurent_injective (by simpa using hm)⟩
  have h3 : f = 0 := h2.eq_zero
  have h4 : p * T n = 0 := by rw [← hf, h3]; simp
  exact (isUnit_T n).mul_left_eq_zero.1 h4

/-- The square exhibiting `R[T;T⁻¹]` as `R ⊗_k k[T;T⁻¹]`. -/
private lemma isPullback_laurent_act {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  letI : Algebra k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.algebraAddMonoidAlgebra
  haveI : IsScalarTower k k[T;T⁻¹] R[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    apply LaurentPolynomial.ext
    intro n
    simp [AddMonoidAlgebra.algebraAddMonoidAlgebra]
    split_ifs <;> simp
  haveI : IsScalarTower k R R[T;T⁻¹] := inferInstance
  haveI : Algebra.IsPushout k R k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.instIsPushout
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R k[T;T⁻¹] R[T;T⁻¹])

/-- The base change of a reduced scheme to `𝔾ₘ` is reduced. -/
private theorem isReduced_pullback_laurent_act {k : Type u} [Field k] {Z : Scheme.{u}}
    [IsReduced Z] (f : Z ⟶ Spec (.of k)) :
    IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) := by
  have key : ∀ (W₀ : Scheme.{u}) [IsAffine W₀] [IsReduced W₀] (g₀ : W₀ ⟶ Spec (.of k)),
      IsReduced (pullback g₀ (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) := by
    intro W₀ _ _ g₀
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (W₀.isoSpec.inv ≫ g₀)
    letI : Algebra k Γ(W₀, ⊤) := θ.hom.toAlgebra
    haveI : IsReduced Γ(W₀, ⊤) := inferInstance
    haveI : IsReduced (Γ(W₀, ⊤)[T;T⁻¹]) := isReduced_laurent_act
    have hP : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₀, ⊤) Γ(W₀, ⊤)[T;T⁻¹])) ≫
        W₀.isoSpec.inv)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k Γ(W₀, ⊤)))))
        g₀ (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) :=
      (isPullback_laurent_act (k := k) (R := Γ(W₀, ⊤))).of_iso (Iso.refl _) W₀.isoSpec.symm
        (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact hθ) (by simp)
    haveI : IsReduced (Spec (.of (Γ(W₀, ⊤)[T;T⁻¹]))) := inferInstance
    exact isReduced_of_isOpenImmersion hP.isoPullback.inv
  exact @IsReduced.of_openCover _ (Scheme.Pullback.openCoverOfLeft Z.affineCover f
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) (fun (i : Z.affineCover.I₀) =>
    key (Z.affineCover.X i) (Z.affineCover.f i ≫ f))

private theorem finitePresentation_laurent_act (k : Type u) [Field k] :
    Algebra.FinitePresentation k k[T;T⁻¹] := by
  haveI : Algebra.FinitePresentation k (Polynomial k) := inferInstance
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    simp [LaurentPolynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  haveI : IsLocalization (Submonoid.powers (Polynomial.X : Polynomial k)) k[T;T⁻¹] := inferInstance
  haveI : Algebra.FinitePresentation (Polynomial k) k[T;T⁻¹] :=
    IsLocalization.Away.finitePresentation Polynomial.X
  exact Algebra.FinitePresentation.trans k (Polynomial k) _

/-- The product of `𝔾ₘ` with a reduced `k`-scheme is reduced. -/
private theorem isReduced_tensor_gm_act {k : Type u} [Field k]
    (V : Over (Spec (.of k))) (hV : IsReduced V.left) :
    IsReduced (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ V).left := by
  have h : IsReduced (pullback V.hom (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :=
    isReduced_pullback_laurent_act (Z := V.left) V.hom
  haveI : IsReduced (pullback V.hom ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom) := h
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _).hom

/-- The projection `𝔾ₘ × V ⟶ V` is an open map. -/
private theorem isOpenMap_snd_gm_act {k : Type u} [Field k]
    (V : Over (Spec (.of k))) :
    IsOpenMap (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) V).left := by
  rw [Over.snd_left]
  haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
    show Flat (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    infer_instance
  haveI : LocallyOfFinitePresentation ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
    show LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr (finitePresentation_laurent_act k))
  exact Scheme.Hom.isOpenMap _

/-! ### Actions detected by two morphisms -/

section

variable {S : Scheme.{u}} (G : Over S) (Yo : Over S) (𝒰 : Yo.left.OpenCover)

/-- The inclusion of a piece of an open cover, as a morphism over `S`. -/
private abbrev pieceHom (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ Yo.hom) ⟶ Yo := Over.homMk (𝒰.f i)

/-- The cover of `G ⊗ Y` induced by a cover of `Y`. -/
private noncomputable def tensorCover : (G ⊗ Yo).left.OpenCover :=
  ⟨⟨𝒰.I₀, fun i => (G ⊗ Over.mk (𝒰.f i ≫ Yo.hom)).left, fun i => (G ◁ pieceHom Yo 𝒰 i).left⟩,
    (Scheme.Pullback.openCoverOfRight 𝒰 G.hom Yo.hom).mem₀⟩

end

/-- An action on `Yo` is determined by its two components. -/
private theorem exists_modObj_of_uniq {S : Scheme.{u}} {G : Over S} [MonObj G] {Wo Yo Zo : Over S}
    [ModObj G Wo] (g'o : Yo ⟶ Wo) (σo : Yo ⟶ Zo)
    (a : G ⊗ Yo ⟶ Yo)
    (hE : a ≫ g'o = (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo))
    (hI : a ≫ σo = snd G Yo ≫ σo)
    (uniq : ∀ (T : Over S) (b₁ b₂ : T ⟶ Yo), IsReduced T.left → b₁ ≫ g'o = b₂ ≫ g'o →
      b₁ ≫ σo = b₂ ≫ σo →
      (∃ p : T.left ⟶ Yo.left, IsOpenMap p ∧ b₁.left ≫ σo.left = p ≫ σo.left) → b₁ = b₂)
    (hred : ∀ V : Over S, IsReduced V.left → IsReduced (G ⊗ V).left)
    (hred1 : IsReduced Yo.left)
    (hopen : ∀ V : Over S, IsOpenMap (snd G V).left) :
    ∃ _ : ModObj G Yo, (ModObj.smul (M := G) (X := Yo)) = a := by
  refine ⟨⟨a, ?_, ?_⟩, rfl⟩
  · show (MonObj.one (X := G) ▷ Yo) ≫ a = (λ_ Yo).hom
    have hiso : IsIso (λ_ Yo).hom.left := inferInstance
    haveI : IsReduced (𝟙_ (Over S) ⊗ Yo).left :=
      isReduced_of_isOpenImmersion (λ_ Yo).hom.left
    have h2 : ((MonObj.one (X := G) ▷ Yo) ≫ a) ≫ σo = (λ_ Yo).hom ≫ σo := by
      rw [Category.assoc, hI, ← Category.assoc]
      simp [leftUnitor_hom]
    refine uniq _ _ _ inferInstance ?_ h2 ⟨(λ_ Yo).hom.left, ?_, ?_⟩
    · have h1 : (MonObj.one (X := G) ▷ Wo) ≫ ModObj.smul (M := G) (X := Wo) = (λ_ Wo).hom :=
        ModObj.one_smul (M := G) Wo
      rw [Category.assoc, hE, ← Category.assoc, ← whisker_exchange, Category.assoc, h1,
        leftUnitor_naturality]
    · exact (Scheme.Hom.isOpenEmbedding (λ_ Yo).hom.left).isOpenMap
    · simpa using congrArg Over.Hom.left h2
  · show (MonObj.mul (X := G) ▷ Yo) ≫ a = (α_ G G Yo).hom ≫ (G ◁ a) ≫ a
    rw [← Iso.inv_comp_eq]
    symm
    haveI : IsReduced (G ⊗ (G ⊗ Yo)).left := hred _ (hred _ hred1)
    have hsnd : (G ◁ a) ≫ snd G Yo = snd G (G ⊗ Yo) ≫ a := by simp
    have h2 : ((G ◁ a) ≫ a) ≫ σo = ((α_ G G Yo).inv ≫ (MonObj.mul (X := G) ▷ Yo) ≫ a) ≫ σo := by
      simp [hI]
    refine uniq _ _ _ inferInstance ?_ h2
      ⟨(snd G (G ⊗ Yo)).left ≫ (snd G Yo).left, ?_, ?_⟩
    · have h1 : (MonObj.mul (X := G) ▷ Wo) ≫ ModObj.smul (M := G) (X := Wo) =
          (α_ G G Wo).hom ≫ (G ◁ ModObj.smul (M := G) (X := Wo)) ≫
            ModObj.smul (M := G) (X := Wo) := ModObj.mul_smul (M := G) Wo
      calc ((G ◁ a) ≫ a) ≫ g'o = (G ◁ a) ≫ (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) := by
            rw [Category.assoc, hE]
        _ = (G ◁ G ◁ g'o) ≫ (G ◁ ModObj.smul (M := G) (X := Wo)) ≫
            ModObj.smul (M := G) (X := Wo) := by
            rw [← Category.assoc, ← whiskerLeft_comp, hE, whiskerLeft_comp, Category.assoc]
        _ = ((α_ G G Yo).inv ≫ (MonObj.mul (X := G) ▷ Yo) ≫ a) ≫ g'o := by
            rw [Category.assoc, Category.assoc, hE, ← Category.assoc (MonObj.mul (X := G) ▷ Yo),
              ← whisker_exchange, Category.assoc, h1, ← Category.assoc ((G ⊗ G) ◁ g'o),
              ← Category.assoc (α_ G G Yo).inv, ← Category.assoc]
            have h4 : (α_ G G Yo).inv ≫ (G ⊗ G) ◁ g'o ≫ (α_ G G Wo).hom = G ◁ G ◁ g'o := by
              rw [associator_naturality_right, Iso.inv_hom_id_assoc]
            rw [h4, Category.assoc]
    · exact (hopen _).comp (hopen _)
    · have h3 : ((G ◁ a) ≫ a) ≫ σo = (snd G (G ⊗ Yo) ≫ snd G Yo) ≫ σo := by
        rw [Category.assoc, hI, ← Category.assoc, hsnd, Category.assoc, hI, Category.assoc]
      simpa using congrArg Over.Hom.left h3

/-- Gluing local actions over an open cover. -/
private theorem exists_glue_action {S : Scheme.{u}} (G : Over S) [MonObj G] {Wo Yo Zo : Over S}
    [ModObj G Wo] (g'o : Yo ⟶ Wo) (σo : Yo ⟶ Zo) (𝒰 : Yo.left.OpenCover)
    (a : ∀ i : 𝒰.I₀, G ⊗ Over.mk (𝒰.f i ≫ Yo.hom) ⟶ Yo)
    (hE : ∀ i, a i ≫ g'o =
      (G ◁ pieceHom Yo 𝒰 i) ≫ (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo))
    (hI : ∀ i, a i ≫ σo =
      snd G (Over.mk (𝒰.f i ≫ Yo.hom)) ≫ pieceHom Yo 𝒰 i ≫ σo)
    (hred : IsReduced (G ⊗ Yo).left)
    (hopen : IsOpenMap (snd G Yo).left)
    (uniq0 : ∀ (T : Scheme.{u}) [IsReduced T] (α₁ α₂ : T ⟶ Yo.left),
      α₁ ≫ g'o.left = α₂ ≫ g'o.left → α₁ ≫ σo.left = α₂ ≫ σo.left →
      (∃ p : T ⟶ Yo.left, IsOpenMap p ∧ α₁ ≫ σo.left = p ≫ σo.left) → α₁ = α₂) :
    ∃ b : G ⊗ Yo ⟶ Yo, (∀ i, (G ◁ pieceHom Yo 𝒰 i) ≫ b = a i) ∧
      b ≫ g'o = (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) ∧
      b ≫ σo = snd G Yo ≫ σo := by
  have hsnd : ∀ i, (G ◁ pieceHom Yo 𝒰 i) ≫ snd G Yo = snd G (Over.mk (𝒰.f i ≫ Yo.hom)) ≫
      pieceHom Yo 𝒰 i := by simp
  have hE' : ∀ i, (a i).left ≫ g'o.left =
      (G ◁ pieceHom Yo 𝒰 i).left ≫ ((G ◁ g'o).left ≫ (ModObj.smul (M := G) (X := Wo)).left) := by
    intro i
    have := congrArg Over.Hom.left (hE i)
    simp only [Over.comp_left] at this
    exact this
  have hI' : ∀ i, (a i).left ≫ σo.left =
      (G ◁ pieceHom Yo 𝒰 i).left ≫ (snd G Yo).left ≫ σo.left := by
    intro i
    have := congrArg Over.Hom.left (hI i)
    have h2 := congrArg Over.Hom.left (hsnd i)
    simp only [Over.comp_left] at this h2
    rw [reassoc_of% h2]
    exact this
  have compat : ∀ i j : 𝒰.I₀, pullback.fst (G ◁ pieceHom Yo 𝒰 i).left (G ◁ pieceHom Yo 𝒰 j).left ≫
      (a i).left =
      pullback.snd (G ◁ pieceHom Yo 𝒰 i).left (G ◁ pieceHom Yo 𝒰 j).left ≫ (a j).left := by
    intro i j
    haveI hi : IsOpenImmersion (G ◁ pieceHom Yo 𝒰 i).left := (tensorCover G Yo 𝒰).map_prop i
    haveI hj : IsOpenImmersion (G ◁ pieceHom Yo 𝒰 j).left := (tensorCover G Yo 𝒰).map_prop j
    haveI : IsReduced (pullback (G ◁ pieceHom Yo 𝒰 i).left (G ◁ pieceHom Yo 𝒰 j).left) :=
      isReduced_of_isOpenImmersion
        (pullback.fst (G ◁ pieceHom Yo 𝒰 i).left (G ◁ pieceHom Yo 𝒰 j).left ≫
          (G ◁ pieceHom Yo 𝒰 i).left)
    have hc := pullback.condition (f := (G ◁ pieceHom Yo 𝒰 i).left)
      (g := (G ◁ pieceHom Yo 𝒰 j).left)
    refine uniq0 _ _ _ ?_ ?_ ⟨(pullback.fst (G ◁ pieceHom Yo 𝒰 i).left
      (G ◁ pieceHom Yo 𝒰 j).left ≫ (G ◁ pieceHom Yo 𝒰 i).left) ≫ (snd G Yo).left, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hE' i, hE' j, ← Category.assoc, hc, Category.assoc]
    · rw [Category.assoc, Category.assoc, hI' i, hI' j, ← Category.assoc, hc, Category.assoc]
    · exact hopen.comp (Scheme.Hom.isOpenEmbedding _).isOpenMap
    · rw [Category.assoc, hI' i]
      simp only [Category.assoc]
  let b₀ : (G ⊗ Yo).left ⟶ Yo.left :=
    Scheme.Cover.glueMorphisms (tensorCover G Yo 𝒰) (fun i => (a i).left) compat
  have hb₀ : ∀ i : 𝒰.I₀, (G ◁ pieceHom Yo 𝒰 i).left ≫ b₀ = (a i).left := fun i =>
    Scheme.Cover.ι_glueMorphisms (tensorCover G Yo 𝒰) (fun i => (a i).left) compat i
  have hσ₀ : b₀ ≫ σo.left = (snd G Yo).left ≫ σo.left := by
    refine (tensorCover G Yo 𝒰).hom_ext _ _ (fun (i : 𝒰.I₀) => ?_)
    show (G ◁ pieceHom Yo 𝒰 i).left ≫ b₀ ≫ σo.left =
      (G ◁ pieceHom Yo 𝒰 i).left ≫ (snd G Yo).left ≫ σo.left
    rw [← Category.assoc, hb₀, hI' i]
  have hg₀ : b₀ ≫ g'o.left = ((G ◁ g'o).left ≫ (ModObj.smul (M := G) (X := Wo)).left) := by
    refine (tensorCover G Yo 𝒰).hom_ext _ _ (fun (i : 𝒰.I₀) => ?_)
    show (G ◁ pieceHom Yo 𝒰 i).left ≫ b₀ ≫ g'o.left =
      (G ◁ pieceHom Yo 𝒰 i).left ≫ (G ◁ g'o).left ≫ (ModObj.smul (M := G) (X := Wo)).left
    rw [← Category.assoc, hb₀, hE' i]
  have hw : b₀ ≫ Yo.hom = (G ⊗ Yo).hom := by
    rw [← Over.w σo, ← Category.assoc, hσ₀, Category.assoc, Over.w σo]
    exact pullback.condition.symm
  refine ⟨Over.homMk b₀ hw, fun i => ?_, ?_, ?_⟩
  · ext1
    simp only [Over.comp_left, Over.homMk_left]
    exact hb₀ i
  · ext1
    simp only [Over.comp_left, Over.homMk_left]
    exact hg₀
  · ext1
    simp only [Over.comp_left, Over.homMk_left]
    exact hσ₀

/-- Local construction of the action on a piece. -/
private theorem exists_local_action {S : Scheme.{u}} {G : Over S} [MonObj G] {Wo Yo Zo : Over S}
    [ModObj G Wo] (g'o : Yo ⟶ Wo) (σo : Yo ⟶ Zo) (𝒰 : Yo.left.OpenCover) (i : 𝒰.I₀)
    (Xo : Over S) [ModObj G Xo] (φ : Xo ≅ Over.mk (𝒰.f i ≫ Yo.hom)) (νo : Xo ⟶ Wo)
    (h1 : φ.hom ≫ pieceHom Yo 𝒰 i ≫ g'o = νo)
    (h2 : ModObj.smul (M := G) (X := Xo) ≫ νo = (G ◁ νo) ≫ ModObj.smul (M := G) (X := Wo))
    (h3 : ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo =
      snd G Xo ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo) :
    ∃ ai : G ⊗ Over.mk (𝒰.f i ≫ Yo.hom) ⟶ Yo,
      ai ≫ g'o = (G ◁ pieceHom Yo 𝒰 i) ≫ (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) ∧
      ai ≫ σo = snd G (Over.mk (𝒰.f i ≫ Yo.hom)) ≫ pieceHom Yo 𝒰 i ≫ σo := by
  refine ⟨(G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i, ?_, ?_⟩
  · have e1 : (G ◁ φ.inv) ≫ (G ◁ νo) = (G ◁ pieceHom Yo 𝒰 i) ≫ (G ◁ g'o) := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← h1, Iso.inv_hom_id_assoc]
    calc ((G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i) ≫ g'o
        = (G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ g'o := by
          simp only [Category.assoc]
      _ = (G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ νo := by rw [h1]
      _ = (G ◁ φ.inv) ≫ (G ◁ νo) ≫ ModObj.smul (M := G) (X := Wo) := by rw [h2]
      _ = _ := by rw [← Category.assoc, e1, Category.assoc]
  · calc ((G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i) ≫ σo
        = (G ◁ φ.inv) ≫ ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo := by
          simp only [Category.assoc]
      _ = (G ◁ φ.inv) ≫ snd G Xo ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo := by rw [h3]
      _ = _ := by
          rw [← Category.assoc, whiskerLeft_snd, Category.assoc, Iso.inv_hom_id_assoc]

/-- A morphism from a reduced source which is compatible with the two components is
equivariant, by uniqueness. -/
private theorem smul_comp_eq_of_uniq {S : Scheme.{u}} {G : Over S} [MonObj G] {Wo Yo Zo : Over S}
    [ModObj G Wo] [ModObj G Yo] (g'o : Yo ⟶ Wo) (σo : Yo ⟶ Zo)
    (hE : ModObj.smul (M := G) (X := Yo) ≫ g'o = (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo))
    (hI : ModObj.smul (M := G) (X := Yo) ≫ σo = snd G Yo ≫ σo)
    (uniq : ∀ (T : Over S) (b₁ b₂ : T ⟶ Yo), IsReduced T.left → b₁ ≫ g'o = b₂ ≫ g'o →
      b₁ ≫ σo = b₂ ≫ σo →
      (∃ p : T.left ⟶ Yo.left, IsOpenMap p ∧ b₁.left ≫ σo.left = p ≫ σo.left) → b₁ = b₂)
    (hred : ∀ V : Over S, IsReduced V.left → IsReduced (G ⊗ V).left)
    (hopen : ∀ V : Over S, IsOpenMap (snd G V).left)
    (Xo : Over S) [ModObj G Xo] (Lo : Xo ⟶ Yo) (νo : Xo ⟶ Wo) (hX : IsReduced Xo.left)
    (hL : IsOpenMap Lo.left) (h1 : Lo ≫ g'o = νo)
    (h2 : ModObj.smul (M := G) (X := Xo) ≫ νo = (G ◁ νo) ≫ ModObj.smul (M := G) (X := Wo))
    (h3 : ModObj.smul (M := G) (X := Xo) ≫ Lo ≫ σo = snd G Xo ≫ Lo ≫ σo) :
    ModObj.smul (M := G) (X := Xo) ≫ Lo = (G ◁ Lo) ≫ ModObj.smul (M := G) (X := Yo) := by
  have h4 : ((G ◁ Lo) ≫ ModObj.smul (M := G) (X := Yo)) ≫ σo = snd G Xo ≫ Lo ≫ σo := by
    rw [Category.assoc, hI, ← Category.assoc, whiskerLeft_snd, Category.assoc]
  refine uniq _ _ _ (hred _ hX) ?_ ?_ ⟨(snd G Xo).left ≫ Lo.left, hL.comp (hopen _), ?_⟩
  · rw [Category.assoc, h1, h2, Category.assoc, hE, ← Category.assoc, ← whiskerLeft_comp, h1]
  · rw [Category.assoc, h3, h4]
  · have : (ModObj.smul (M := G) (X := Xo) ≫ Lo) ≫ σo = (snd G Xo ≫ Lo) ≫ σo := by
      rw [Category.assoc, h3, Category.assoc]
    simpa using congrArg Over.Hom.left this

/-- The action on `Yo`, glued from the actions on the pieces of a cover. -/
private theorem exists_modObj_of_cover {S : Scheme.{u}} {G : Over S} [MonObj G]
    {Wo Yo Zo : Over S} [ModObj G Wo] (g'o : Yo ⟶ Wo) (σo : Yo ⟶ Zo) (𝒰 : Yo.left.OpenCover)
    (hredG : ∀ V : Over S, IsReduced V.left → IsReduced (G ⊗ V).left)
    (hopenG : ∀ V : Over S, IsOpenMap (snd G V).left)
    (hredY : IsReduced Yo.left)
    (uniq0 : ∀ (T : Scheme.{u}) [IsReduced T] (α₁ α₂ : T ⟶ Yo.left),
      α₁ ≫ g'o.left = α₂ ≫ g'o.left → α₁ ≫ σo.left = α₂ ≫ σo.left →
      (∃ p : T ⟶ Yo.left, IsOpenMap p ∧ α₁ ≫ σo.left = p ≫ σo.left) → α₁ = α₂)
    (loc : ∀ i : 𝒰.I₀, ∃ (Xo : Over S) (_ : ModObj G Xo) (φ : Xo ≅ Over.mk (𝒰.f i ≫ Yo.hom))
      (νo : Xo ⟶ Wo), φ.hom ≫ pieceHom Yo 𝒰 i ≫ g'o = νo ∧
        ModObj.smul (M := G) (X := Xo) ≫ νo = (G ◁ νo) ≫ ModObj.smul (M := G) (X := Wo) ∧
        ModObj.smul (M := G) (X := Xo) ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo =
          snd G Xo ≫ φ.hom ≫ pieceHom Yo 𝒰 i ≫ σo) :
    ∃ _ : ModObj G Yo,
      ModObj.smul (M := G) (X := Yo) ≫ g'o = (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) ∧
      ModObj.smul (M := G) (X := Yo) ≫ σo = snd G Yo ≫ σo ∧
      ∀ (Xo : Over S) [ModObj G Xo] (Lo : Xo ⟶ Yo) (νo : Xo ⟶ Wo), IsReduced Xo.left →
        IsOpenMap Lo.left → Lo ≫ g'o = νo →
        ModObj.smul (M := G) (X := Xo) ≫ νo = (G ◁ νo) ≫ ModObj.smul (M := G) (X := Wo) →
        ModObj.smul (M := G) (X := Xo) ≫ Lo ≫ σo = snd G Xo ≫ Lo ≫ σo →
        ModObj.smul (M := G) (X := Xo) ≫ Lo = (G ◁ Lo) ≫ ModObj.smul (M := G) (X := Yo) := by
  have ha : ∀ i : 𝒰.I₀, ∃ ai : G ⊗ Over.mk (𝒰.f i ≫ Yo.hom) ⟶ Yo,
      ai ≫ g'o = (G ◁ pieceHom Yo 𝒰 i) ≫ (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) ∧
      ai ≫ σo = snd G (Over.mk (𝒰.f i ≫ Yo.hom)) ≫ pieceHom Yo 𝒰 i ≫ σo := by
    intro i
    obtain ⟨Xo, actX, φ, νo, h1, h2, h3⟩ := loc i
    exact exists_local_action g'o σo 𝒰 i Xo φ νo h1 h2 h3
  choose a hE hI using ha
  obtain ⟨b, -, hbE, hbI⟩ := exists_glue_action G g'o σo 𝒰 a hE hI (hredG _ hredY)
    (hopenG Yo) uniq0
  have uniq : ∀ (T : Over S) (b₁ b₂ : T ⟶ Yo), IsReduced T.left → b₁ ≫ g'o = b₂ ≫ g'o →
      b₁ ≫ σo = b₂ ≫ σo →
      (∃ p : T.left ⟶ Yo.left, IsOpenMap p ∧ b₁.left ≫ σo.left = p ≫ σo.left) → b₁ = b₂ := by
    intro T b₁ b₂ hT h1 h2 hp
    have := uniq0 T.left b₁.left b₂.left (by simpa using congrArg Over.Hom.left h1)
      (by simpa using congrArg Over.Hom.left h2) hp
    exact Over.OverMorphism.ext this
  obtain ⟨inst, hinst⟩ := exists_modObj_of_uniq g'o σo b hbE hbI uniq hredG hredY hopenG
  have hE' : ModObj.smul (M := G) (X := Yo) ≫ g'o =
      (G ◁ g'o) ≫ ModObj.smul (M := G) (X := Wo) := by
    rw [hinst]; exact hbE
  have hI' : ModObj.smul (M := G) (X := Yo) ≫ σo = snd G Yo ≫ σo := by
    rw [hinst]; exact hbI
  refine ⟨inst, hE', hI', ?_⟩
  intro Xo _ Lo νo hX hL h1 h2 h3
  exact smul_comp_eq_of_uniq g'o σo hE' hI' uniq hredG hopenG Xo Lo νo hX hL h1 h2 h3

/-! ### Geometry of the normalization -/

/-- Uniqueness of morphisms into the normalization `Y''` of `W' ×_W W''` in `P°`: two morphisms
from a reduced scheme with the same components `g'`, `σ''`, which are generically over `P°`,
agree. -/
private theorem uniq0_normalization {W W' W'' B'' Y'' : Scheme.{u}} {σ : W' ⟶ W} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} (V : B''.Opens) {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''}
    (hσ'' : σ'' ≫ g = g' ≫ σ) [QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι]
    (e : Y'' ≅ @Scheme.Hom.normalization _ _ ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι _
      (instQuasiSeparatedOfMonoScheme _))
    (he : e.hom ≫ @Scheme.Hom.fromNormalization _ _ ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V).ι _
        (instQuasiSeparatedOfMonoScheme _) = pullback.lift g' σ'' hσ''.symm)
    (hdense : Dense (((σ'' ≫ f'') ⁻¹ᵁ V : Y''.Opens) : Set Y''))
    (T : Scheme.{u}) [IsReduced T] (α₁ α₂ : T ⟶ Y'') (h1 : α₁ ≫ g' = α₂ ≫ g')
    (h2 : α₁ ≫ σ'' = α₂ ≫ σ'')
    (hp : ∃ p : T ⟶ Y'', IsOpenMap p ∧ α₁ ≫ σ'' = p ≫ σ'') : α₁ = α₂ := by
  obtain ⟨p, hpo, hpσ⟩ := hp
  haveI : IsSeparated (pullback.lift g' σ'' hσ''.symm) := by
    rw [← he]; exact isSeparated_fromNormalization_act _ e
  haveI : IsIso (pullback.lift g' σ'' hσ''.symm ∣_ ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V)) := by
    rw [← he]; exact isIso_restrict_normalization_act _ e
  refine ext_of_dense_isIso_restrict (pullback.lift g' σ'' hσ''.symm)
    ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V) α₁ α₂ ?_ ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, h1]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, h2]
  · have hopen : ((α₁ ≫ pullback.lift g' σ'' hσ''.symm) ⁻¹ᵁ ((pullback.snd σ g ≫ f'') ⁻¹ᵁ V) :
        T.Opens) = p ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ V) := by
      ext x
      show f'' (pullback.snd σ g (pullback.lift g' σ'' hσ''.symm (α₁ x))) ∈ V ↔
        f'' (σ'' (p x)) ∈ V
      have h3 : (pullback.snd σ g) ((pullback.lift g' σ'' hσ''.symm) (α₁ x)) = σ'' (α₁ x) := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
      have h4 : σ'' (α₁ x) = σ'' (p x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpσ]
      rw [h3, h4]
    rw [hopen]
    exact hdense.preimage hpo

/-- A subset which is dense in every piece of an open cover is dense. -/
private theorem dense_of_cover {Y : Scheme.{u}} (𝒰 : Y.OpenCover) (O : Y.Opens)
    (h : ∀ i, Dense (((𝒰.f i) ⁻¹ᵁ O : (𝒰.X i).Opens) : Set (𝒰.X i))) :
    Dense (O : Set Y) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  have hopen : IsOpen ((𝒰.f i) ⁻¹' U) := hU.preimage (𝒰.f i).continuous
  obtain ⟨z, hz1, hz2⟩ := (dense_iff_inter_open.1 (h i)) _ hopen ⟨y, hx⟩
  exact ⟨𝒰.f i z, hz1, hz2⟩

/-- **Local data on a piece**, from an abstract Rees model `(X, σ_X, ν_X)` and its identification
`l` with the preimage `σ''⁻¹(U)`. -/
private theorem local_data_aux {k : Type u} [Field k]
    {B B'' W W' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {f : W ⟶ B} {σ : W' ⟶ W}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    {g : W'' ⟶ W} {f'' : W'' ⟶ B''} (D'' : Mori.Divisor B'')
    {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''} (hσ'' : σ'' ≫ g = g' ≫ σ)
    (hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'') (U : W''.affineOpens)
    {X : Scheme.{u}} (σX : X ⟶ U.1.toScheme)
    (νX : X ⟶ (pullback.snd σ g ⁻¹ᵁ U.1).toScheme)
    (hkX : (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) ≫ σ ≫ f ≫ sB =
      σX ≫ U.1.ι ≫ f'' ≫ sB'')
    (act : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB'')))
    (hinv : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫ σX =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫ σX)
    (hequiv : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫
          (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB))
            (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) hkX) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left)
    (hnorm : IsNormal X)
    (hdense : Dense ((νX ⁻¹ᵁ ((pullback.snd σ g ⁻¹ᵁ U.1).ι ⁻¹ᵁ
      ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl)) : X.Opens) : Set X))
    (l : X ≅ (σ'' ⁻¹ᵁ U.1).toScheme)
    (hl1 : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ pullback.lift g' σ'' hσ''.symm =
      νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι)
    (hl2 : l.hom ≫ σ'' ∣_ U.1 = σX) :
    (∃ (Xo : Over (Spec (.of k)))
        (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo)
        (φ : Xo ≅ Over.mk ((σ'' ⁻¹ᵁ U.1).ι ≫ σ'' ≫ f'' ≫ sB''))
        (νo : Xo ⟶ Over.mk (σ ≫ f ≫ sB)),
      φ.hom ≫ Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
          Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk = νo ∧
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ νo =
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ◁ νo) ≫
            ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σ ≫ f ≫ sB)) ∧
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ φ.hom ≫
            Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
            Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'' =
          snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo ≫ φ.hom ≫
            Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
            Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'') ∧
    IsReduced (σ'' ⁻¹ᵁ U.1).toScheme ∧
    Dense ((((σ'' ⁻¹ᵁ U.1).ι ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl) :
      (σ'' ⁻¹ᵁ U.1).toScheme.Opens)) : Set (σ'' ⁻¹ᵁ U.1).toScheme) := by
  have hlσ : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' = (l.hom ≫ σ'' ∣_ U.1) ≫ U.1.ι := by
    rw [Category.assoc, morphismRestrict_ι]
  have hlg : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ g' =
      νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g := by
    have := congrArg (· ≫ pullback.fst σ g) hl1
    simpa using this
  have hlsnd : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' =
      νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.snd σ g := by
    have := congrArg (· ≫ pullback.snd σ g) hl1
    simpa using this
  refine ⟨⟨_, act, Over.isoMk l ?_, Over.homMk (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫
    pullback.fst σ g) hkX, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' ≫ f'' ≫ sB'' = _
    rw [← Category.assoc (σ'' ⁻¹ᵁ U.1).ι σ'', ← Category.assoc l.hom, hlσ, hl2, Category.assoc]
    rfl
  · refine Over.OverMorphism.ext ?_
    simp only [Over.comp_left, Over.isoMk_hom_left, Over.homMk_left]
    exact hlg
  · refine Over.OverMorphism.ext ?_
    simpa only [Over.comp_left, Over.homMk_left] using hequiv
  · refine Over.OverMorphism.ext ?_
    simp only [Over.comp_left, Over.isoMk_hom_left, Over.homMk_left, Category.assoc]
    rw [hlσ, hl2, reassoc_of% hinv]
  · haveI : IsNormal X := hnorm
    haveI : AlgebraicGeometry.IsReduced X := isReduced_of_isNormal _
    exact isReduced_of_isOpenImmersion l.inv
  · have hq : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' ≫ f'' =
        νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.snd σ g ≫ f'' := by
      rw [← Category.assoc (σ'' ⁻¹ᵁ U.1).ι σ'', ← Category.assoc l.hom, hlsnd]
      simp only [Category.assoc]
    have hopen : (l.hom ⁻¹ᵁ ((σ'' ⁻¹ᵁ U.1).ι ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl))) =
        νX ⁻¹ᵁ ((pullback.snd σ g ⁻¹ᵁ U.1).ι ⁻¹ᵁ
          ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl)) := by
      show (l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl =
        (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl
      rw [hq]
    let D : (σ'' ⁻¹ᵁ U.1).toScheme.Opens :=
      (σ'' ⁻¹ᵁ U.1).ι ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl)
    have hD : Dense (((l.hom ⁻¹ᵁ D : X.Opens)) : Set X) := by
      show Dense (((l.hom ⁻¹ᵁ ((σ'' ⁻¹ᵁ U.1).ι ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl))) :
        X.Opens) : Set X)
      rw [hopen]; exact hdense
    have hD2 := hD.preimage (Scheme.Hom.isOpenEmbedding l.inv).isOpenMap
    have hset : (D : Set (σ'' ⁻¹ᵁ U.1).toScheme) =
        l.inv ⁻¹' ((l.hom ⁻¹ᵁ D : X.Opens) : Set X) := by
      ext y
      have key : l.hom (l.inv y) = y := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      constructor
      · intro hy
        show l.hom (l.inv y) ∈ D
        rw [key]; exact hy
      · intro hy
        have hy' : l.hom (l.inv y) ∈ D := hy
        rw [key] at hy'; exact hy'
    rw [hset]; exact hD2

set_option maxHeartbeats 4000000 in
/-- **Local data on a piece**, from the Rees-algebra model and its identification with the
preimage of the piece. -/
private theorem local_data {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W W' B'' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''} (hσ'' : σ'' ≫ g = g' ≫ σ)
    [QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι]
    (e : Y'' ≅ @Scheme.Hom.normalization _ _
      ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _))
    (he : e.hom ≫ @Scheme.Hom.fromNormalization _ _
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _) =
      pullback.lift g' σ'' hσ''.symm)
    (hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'') (U : W''.affineOpens) :
    (∃ (Xo : Over (Spec (.of k)))
        (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo)
        (φ : Xo ≅ Over.mk ((σ'' ⁻¹ᵁ U.1).ι ≫ σ'' ≫ f'' ≫ sB''))
        (νo : Xo ⟶ Over.mk (σ ≫ f ≫ sB)),
      φ.hom ≫ Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
          Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk = νo ∧
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ νo =
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ◁ νo) ≫
            ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σ ≫ f ≫ sB)) ∧
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ φ.hom ≫
            Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
            Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'' =
          snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo ≫ φ.hom ≫
            Over.homMk (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (σ'' ⁻¹ᵁ U.1).ι ≫
            Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'') ∧
    AlgebraicGeometry.IsReduced (σ'' ⁻¹ᵁ U.1).toScheme ∧
    Dense ((((σ'' ⁻¹ᵁ U.1).ι ⁻¹ᵁ ((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl) :
      (σ'' ⁻¹ᵁ U.1).toScheme.Opens)) : Set (σ'' ⁻¹ᵁ U.1).toScheme) := by
  obtain ⟨νX, hfin, hν, hkX, act, hgr, hinv, hequiv, hs, hbir, hnorm, hnoeth, hdense⟩ :=
    IsCobordantBlowup.exists_isFinite_reesModel_toPullback hW hK hσ hβ hbc U
  obtain ⟨l, hl1, hl2, -, -⟩ :=
    IsCobordantBlowup.exists_unique_iso_reesModel_preimage s hW hK hβ hbc hσ'' e he U νX hfin
      hν hs hbir
  exact local_data_aux D'' hσ'' hk U _ νX hkX act hinv hequiv hnorm hdense l hl1 hl2

/-- The compatibility of the identification with the actions, from the abstract uniqueness. -/
private theorem final_clause_aux {k : Type u} [Field k]
    {B B'' W W' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {f : W ⟶ B} {σ : W' ⟶ W}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''} (hσ'' : σ'' ≫ g = g' ≫ σ)
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ'' ≫ f'' ≫ sB''))]
    (hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'')
    (hfin : ∀ (Xo : Over (Spec (.of k)))
      [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo]
      (Lo : Xo ⟶ Over.mk (σ'' ≫ f'' ≫ sB'')) (νo : Xo ⟶ Over.mk (σ ≫ f ≫ sB)),
      AlgebraicGeometry.IsReduced Xo.left → IsOpenMap Lo.left →
      Lo ≫ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk = νo →
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ νo =
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ◁ νo) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB)) →
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ Lo ≫
          Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'' =
        snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo ≫ Lo ≫
          Over.homMk (U := Over.mk (σ'' ≫ f'' ≫ sB'')) (V := Over.mk (f'' ≫ sB'')) σ'' →
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Xo) ≫ Lo =
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ◁ Lo) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ'' ≫ f'' ≫ sB'')))
    (U : W''.affineOpens) {X : Scheme.{u}} (σX : X ⟶ U.1.toScheme)
    (νX : X ⟶ (pullback.snd σ g ⁻¹ᵁ U.1).toScheme)
    (hνσ : νX ≫ (pullback.snd σ g ∣_ U.1) = σX)
    (hkX : (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) ≫ σ ≫ f ≫ sB =
      σX ≫ U.1.ι ≫ f'' ≫ sB'')
    (actX : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB'')))
    (hinvX : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫ σX =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫ σX)
    (hequivX : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫
          (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB))
            (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) hkX) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left)
    (hnorm : IsNormal X) (l : X ≅ (σ'' ⁻¹ᵁ U.1).toScheme)
    (hl : (l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι) ≫ σ'' ≫ f'' ≫ sB'' = σX ≫ U.1.ι ≫ f'' ≫ sB'')
    (hlν : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ pullback.lift g' σ'' hσ''.symm =
      νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι) :
    (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))).left ≫ l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι =
      ((_ ◁ Over.homMk (U := Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB''))
          (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι) hl) ≫
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left := by
  haveI : IsNormal X := hnorm
  haveI : AlgebraicGeometry.IsReduced X := isReduced_of_isNormal _
  have hlσ : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ σ'' = σX ≫ U.1.ι := by
    have := congrArg (· ≫ pullback.snd σ g) hlν
    simp only [Category.assoc, pullback.lift_snd] at this
    rw [this, ← hνσ, Category.assoc, morphismRestrict_ι]
  have hlg : l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι ≫ g' =
      νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g := by
    have := congrArg (· ≫ pullback.fst σ g) hlν
    simpa using this
  have h := hfin (Over.mk (σX ≫ U.1.ι ≫ f'' ≫ sB'')) (Over.homMk (l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι) hl)
    (Over.homMk (νX ≫ (pullback.snd σ g ⁻¹ᵁ U.1).ι ≫ pullback.fst σ g) hkX)
    (inferInstanceAs (AlgebraicGeometry.IsReduced X))
    (Scheme.Hom.isOpenEmbedding (l.hom ≫ (σ'' ⁻¹ᵁ U.1).ι)).isOpenMap
    (by
      refine Over.OverMorphism.ext ?_
      simp only [Over.comp_left, Over.homMk_left, Category.assoc]
      exact hlg)
    (by
      refine Over.OverMorphism.ext ?_
      simpa only [Over.comp_left, Over.homMk_left] using hequivX)
    (by
      refine Over.OverMorphism.ext ?_
      simp only [Over.comp_left, Over.homMk_left, Category.assoc]
      rw [hlσ, reassoc_of% hinvX])
  simpa only [Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left h

/-- **The torus action on the base change of a cobordant blow-up.** Let `σ : W' ⟶ W` be the
cobordant blow-up, with exceptional coordinate `s` and action `a'` of `𝔾ₘ`, of the log smooth
`B`-scheme `(W, D_W, f)` along a centre `K^{1/d}`, `β : (B'', D'') ⟶ (B, D_B)` a base modification,
`g : W'' ⟶ W`, `f'' : W'' ⟶ B''` the base change of `(W, D_W, f)` along `β`, and
`ν' = (g', σ'') : Y'' ⟶ W' ×_W W''` the normalization of `W' ×_W W''` in its part over
`B'' ∖ D''`. Then there is an action `a''` of `𝔾ₘ` on `Y''` with `g' ∘ a'' = a' ∘ (id × g')` and
`σ'' ∘ a'' = σ'' ∘ pr`, such that for every affine open `U''` of `W''`, every action on the
Rees-algebra model `X_{U''}` with `σ_X` invariant and every morphism `ν_X : X_{U''} ⟶ W' ×_W U''`
over `U''` whose component in `W'` is equivariant, an isomorphism `λ : X_{U''} ≅ σ''⁻¹(U'')` with
`ν' ∘ λ = ν_X` is equivariant. -/
@[mmp "lem_tzn1_cb_blowup_base_change_action"]
public theorem IsCobordantBlowup.exists_modObj_normalization_pullback {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W W' B'' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {g' : Y'' ⟶ W'} {σ'' : Y'' ⟶ W''} (hσ'' : σ'' ≫ g = g' ≫ σ)
    [QuasiCompact ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι]
    (e : Y'' ≅ @Scheme.Hom.normalization _ _
      ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _))
    (he : e.hom ≫ @Scheme.Hom.fromNormalization _ _
        ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl).ι _ (instQuasiSeparatedOfMonoScheme _) =
      pullback.lift g' σ'' hσ''.symm) :
    ∃ (hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'')
      (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ'' ≫ f'' ≫ sB''))),
      (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left ≫ g' =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left ∧
      (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left ≫ σ'' =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left ≫ σ'' ∧
      ∀ (U'' : W''.affineOpens),
        let A := Algebra.adjoin Γ(W'', U'')
          (weightedReesAlgebra (K.comap g) d U'' : Set Γ(W'', U'')[T;T⁻¹])
        let X : (Spec (.of A)).Opens := ⟨((Spec (.of A)).zeroLocus (U := ⊤)
            ((Scheme.ΓSpecIso (.of A)).inv ''
              {x | ↑x ∈ weightedReesVertexIdeal (K.comap g) d U''}))ᶜ,
          (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩
        let σX : X.toScheme ⟶ U''.1.toScheme :=
          X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W'', U'') A)) ≫ U''.2.isoSpec.inv
        let PU : (pullback σ g).Opens := pullback.snd σ g ⁻¹ᵁ U''.1
        ∀ (νX : X.toScheme ⟶ PU.toScheme), νX ≫ (pullback.snd σ g ∣_ U''.1) = σX →
          ∀ (hkX : (νX ≫ PU.ι ≫ pullback.fst σ g) ≫ σ ≫ f ≫ sB =
              σX ≫ U''.1.ι ≫ f'' ≫ sB'')
            (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))),
          (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))).left ≫ σX =
            (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))).left ≫ σX →
          (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))).left ≫
              (νX ≫ PU.ι ≫ pullback.fst σ g) =
            ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) (νX ≫ PU.ι ≫ pullback.fst σ g) hkX) ≫
              ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
                (X := Over.mk (σ ≫ f ≫ sB))).left →
          ∀ (l : X.toScheme ≅ (σ'' ⁻¹ᵁ U''.1).toScheme)
            (hl : (l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι) ≫ σ'' ≫ f'' ≫ sB'' = σX ≫ U''.1.ι ≫ f'' ≫ sB''),
          l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι ≫ pullback.lift g' σ'' hσ''.symm = νX ≫ PU.ι →
          (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))).left ≫ l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι =
            ((_ ◁ Over.homMk (U := Over.mk (σX ≫ U''.1.ι ≫ f'' ≫ sB''))
                (V := Over.mk (σ'' ≫ f'' ≫ sB'')) (l.hom ≫ (σ'' ⁻¹ᵁ U''.1).ι) hl) ≫
              ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
                (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left := by
  have hbc' := hbc
  obtain ⟨hqcZ, eZ, hg, hf'', -⟩ := hbc'
  have h1 : g ≫ f = f'' ≫ β := by
    rw [← hg, ← hf'']
    simp only [Category.assoc]
    rw [pullback.condition]
  have hgf : g ≫ f ≫ sB = f'' ≫ sB'' := by
    rw [← Category.assoc, h1, Category.assoc, hβ.comp_eq]
  have hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'' := by
    rw [← hgf, ← Category.assoc σ'' g, hσ'', Category.assoc]
  have hcov : TopologicalSpace.IsOpenCover (fun U : W''.affineOpens => σ'' ⁻¹ᵁ U.1) := by
    show ⨆ U : W''.affineOpens, σ'' ⁻¹ᵁ U.1 = ⊤
    rw [← Scheme.Hom.preimage_iSup]
    have := iSup_affineOpens_eq_top W''
    simp [this]
  let 𝒰 : Y''.OpenCover := Y''.openCoverOfIsOpenCover (fun U : W''.affineOpens => σ'' ⁻¹ᵁ U.1) hcov
  have hloc := fun U : W''.affineOpens =>
    local_data hW hK hσ hβ hbc hσ'' e he hk U
  have hredY : AlgebraicGeometry.IsReduced Y'' :=
    @IsReduced.of_openCover Y'' 𝒰 (fun i => (hloc i).2.1)
  have hdense0 : Dense (((σ'' ≫ f'') ⁻¹ᵁ D''.supp.compl : Y''.Opens) : Set Y'') :=
    dense_of_cover 𝒰 _ (fun i => (hloc i).2.2)
  obtain ⟨inst, hE, hI, hfin⟩ := exists_modObj_of_cover
    (G := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Wo := Over.mk (σ ≫ f ≫ sB))
    (Yo := Over.mk (σ'' ≫ f'' ≫ sB'')) (Zo := Over.mk (f'' ≫ sB''))
    (Over.homMk g' hk) (Over.homMk σ'') 𝒰
    (fun V hV => isReduced_tensor_gm_act V hV) (fun V => isOpenMap_snd_gm_act V) hredY
    (fun T _ α₁ α₂ h1 h2 hp =>
      uniq0_normalization D''.supp.compl hσ'' e he hdense0 T α₁ α₂ h1 h2 hp)
    (fun i => (hloc i).1)
  refine ⟨hk, inst, congrArg Over.Hom.left hE, congrArg Over.Hom.left hI, ?_⟩
  intro U A X σX PU νX hνσ hkX actX hinvX hequivX l hl hlν
  obtain ⟨hnorm, -, -⟩ := IsToroidalCentre.isNormal_isNoetherian_dense_reesModel hW hK hβ hbc U
  exact final_clause_aux hσ'' hk hfin U σX νX hνσ hkX actX hinvX hequivX hnorm l hl hlν

end MMP
