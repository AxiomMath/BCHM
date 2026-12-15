module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs

/-!
# Derivations of the structure sheaf of an affine scheme

Let `X` be an affine scheme with ring of global sections `A = Γ(X, ⊤)`, and let `g : X ⟶ T` be a
morphism of schemes whose image lies in an affine open `R' ⊆ T` with ring of sections `S`.
A derivation `δ` of the sheaf `𝒪_X` relative to `g` (a compatible family of additive maps
`δ_O : 𝒪_X(O) → 𝒪_X(O)` satisfying the Leibniz rule and killing the pull-backs of the local
sections of `𝒪_T`) is determined by its value `δ_X` on `A`. Conversely every derivation
`d : A → A` killing `g^* S` is `δ_X` for such a `δ`. Moreover, for an ideal `J ⊆ A` with
associated ideal sheaf `J̃`, the derivation `δ` preserves `J̃` if and only if `δ_X(J) ⊆ J`.

## Main results

* `derivation_correspondence_of_isAffine`: a derivation of `𝒪_X` relative to `g` is determined by
  its value on `Γ(X, ⊤)`, every derivation of `Γ(X, ⊤)` killing `g^* S` arises in this way, and
  such a derivation preserves `J̃` if and only if its value on `Γ(X, ⊤)` maps `J` into `J`.

## Implementation notes

* The affine scheme `Spec A` is an arbitrary scheme `X` with `[IsAffine X]`, and `A` is
  `Γ(X, ⊤)`; the affine open `R' = Spec S` is an element of `T.affineOpens`, with `S = Γ(T, R')`,
  and `g^* : S → A` is `g.appLE R' ⊤ _`.
* Derivations of `𝒪_X` killing the pull-backs of local sections of `𝒪_T` are the derivations
  `(PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c`. Derivations of `A` are
  `ℤ`-derivations `Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)`.
* The ideal sheaf `J̃` is `Scheme.IdealSheafData.ofIdealTop J`. An ideal sheaf is recorded by its
  ideals on affine opens, so `δ(J̃(O)) ⊆ J̃(O)` is required for affine opens `O`; this is
  `IsLogDerivation (Scheme.IdealSheafData.ofIdealTop J) δ`. By the sheaf property it is equivalent
  to the same inclusion on every open.
* The proof extends `d` to every affine open `W` along the étale restriction map
  `Γ(X, ⊤) → Γ(X, W)`, and glues these extensions over a cover of an arbitrary open.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace AffineSectionsAux

section Algebra

open KaehlerDifferential

/-- Along an étale ring map `α : A → B`, every `ℤ`-derivation of `A` extends to `B`. -/
private theorem exists_derivation_of_etale {A B : Type*} [CommRing A] [CommRing B] (α : A →+* B)
    (hα : α.Etale) (θ : Derivation ℤ A A) :
    ∃ D : Derivation ℤ B B, ∀ a, D (α a) = α (θ a) := by
  letI := α.toAlgebra
  haveI : Algebra.Etale A B := hα
  haveI : Algebra.FormallyEtale A B := inferInstance
  let θ'' : Derivation ℤ A B := (Algebra.linearMap A B).compDer θ
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ A B
  let g : Ω[A⁄ℤ] →ₗ[A] B := θ''.liftKaehlerDifferential
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D ℤ B), fun a => ?_⟩
  have := hb.lift_eq g (KaehlerDifferential.D ℤ A a)
  simp only [KaehlerDifferential.map_D] at this
  show hb.lift g (KaehlerDifferential.D ℤ B (algebraMap A B a)) = _
  rw [this]
  exact Derivation.liftKaehlerDifferential_comp_D θ'' a

/-- Along an étale ring map `α : A → B`, additive maps `B → C` satisfying the Leibniz rule
(twisted by `β : B → C`) are determined by their restriction to `A`. -/
private theorem eq_of_etale {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (α : A →+* B)
    (β : B →+* C)
    (hα : α.Etale) (D₁ D₂ : B →+ C) (h₁ : ∀ x y, D₁ (x * y) = β x * D₁ y + β y * D₁ x)
    (h₂ : ∀ x y, D₂ (x * y) = β x * D₂ y + β y * D₂ x)
    (h : ∀ a, D₁ (α a) = D₂ (α a)) : D₁ = D₂ := by
  letI := α.toAlgebra
  letI := β.toAlgebra
  letI : Algebra A C := (β.comp α).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale A B := hα
  haveI : Algebra.FormallyEtale A B := inferInstance
  obtain ⟨E₁, hE₁⟩ : ∃ E : Derivation ℤ B C, ∀ b, E b = D₁ b :=
    ⟨Derivation.mk' D₁.toIntLinearMap (fun a b => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact h₁ a b), fun _ => rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : Derivation ℤ B C, ∀ b, E b = D₂ b :=
    ⟨Derivation.mk' D₂.toIntLinearMap (fun a b => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact h₂ a b), fun _ => rfl⟩
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ A B
  have key : E₁.liftKaehlerDifferential = E₂.liftKaehlerDifferential := by
    apply hb.algHom_ext
    intro x
    have : ((E₁.liftKaehlerDifferential.restrictScalars A).comp (map ℤ ℤ A B)) =
      ((E₂.liftKaehlerDifferential.restrictScalars A).comp (map ℤ ℤ A B)) := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      show E₁.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A a)) =
        E₂.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A a))
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
        Derivation.liftKaehlerDifferential_comp_D, hE₁, hE₂]
      exact h a
    exact LinearMap.congr_fun this x
  ext b
  have := LinearMap.congr_fun key (KaehlerDifferential.D ℤ B b)
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, hE₁,
    hE₂] at this
  exact this

/-- Along an étale ring map `α : A → B`, `ℤ`-derivations of `B` are determined by their
restriction to `A`. -/
private theorem derivation_eq_of_etale {A B : Type*} [CommRing A] [CommRing B] (α : A →+* B)
    (hα : α.Etale) (D₁ D₂ : Derivation ℤ B B) (h : ∀ a, D₁ (α a) = D₂ (α a)) : D₁ = D₂ := by
  have := eq_of_etale α (RingHom.id B) hα D₁.toLinearMap.toAddMonoidHom
    D₂.toLinearMap.toAddMonoidHom (fun x y => by simpa using D₁.leibniz x y)
    (fun x y => by simpa using D₂.leibniz x y) h
  ext b
  exact DFunLike.congr_fun this b

end Algebra

section Scheme

/-- The restriction map of the structure sheaf. -/
private abbrev resMap {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem resMap_comp {X : Scheme.{u}} {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(X, W)) : resMap h' (resMap h s) = resMap (h'.trans h) s := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

private theorem etale_res {X : Scheme.{u}} {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) : (resMap h).Etale := by
  have := HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance ⟨W, hW⟩ ⟨W', hW'⟩
    (by simpa using h)
  convert this using 2
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).symm

private theorem resMap_appLE {U M : Scheme.{u}} (φ : U ⟶ M) {V : M.Opens} {W W' : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W) (a : Γ(M, V)) :
    resMap h' (φ.appLE V W h a) = φ.appLE V W' (h'.trans h) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_map]

private theorem appLE_resMap {U M : Scheme.{u}} (φ : U ⟶ M) {V V' : M.Opens} {W : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V') (h' : V' ≤ V) (a : Γ(M, V)) :
    φ.appLE V' W h (resMap h' a) = φ.appLE V W (h.trans (φ.preimage_mono h')) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

private theorem exists_affine_nhd (X : Scheme.{u}) {O : X.Opens} {x : X} (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨W, hW, hxW, hWO⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  exact ⟨W, hW, hxW, hWO⟩

/-- Sections of the structure sheaf that agree locally are equal. -/
private theorem ext_of_local {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ resMap hW' s = resMap hW' t) :
    s = t := by
  choose! W' hW' hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : W => W' x) W
    (fun x => homOfLE (hW' x x.2)) ?_ s t (fun x => hst x x.2)
  intro x hxW
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx x hxW⟩

section Local

variable {X : Scheme.{u}} [IsAffine X] (d : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))

/-- `D` is the extension of `d` to `W`: it is a derivation of `Γ(X, W)` with
`D (a|_W) = (d a)|_W`. -/
private def IsExt (W : X.Opens) (D : Derivation ℤ Γ(X, W) Γ(X, W)) : Prop :=
  ∀ a : Γ(X, ⊤), D (resMap le_top a) = resMap le_top (d a)

private theorem exists_isExt {W : X.Opens} (hW : IsAffineOpen W) : ∃ D, IsExt d W D :=
  exists_derivation_of_etale (resMap (le_top : W ≤ ⊤)) (etale_res (isAffineOpen_top X) hW le_top) d

private theorem isExt_unique {W : X.Opens} (hW : IsAffineOpen W)
    {D D' : Derivation ℤ Γ(X, W) Γ(X, W)} (hD : IsExt d W D) (hD' : IsExt d W D') : D = D' :=
  derivation_eq_of_etale (resMap (le_top : W ≤ ⊤)) (etale_res (isAffineOpen_top X) hW le_top) D D'
    (fun a => by rw [hD, hD'])

private theorem isExt_res_apply {W W' : X.Opens} (hW : IsAffineOpen W) (h' : W' ≤ W)
    {D : Derivation ℤ Γ(X, W) Γ(X, W)} {D' : Derivation ℤ Γ(X, W') Γ(X, W')}
    (hD : IsExt d W D) (hD' : IsExt d W' D') (s : Γ(X, W)) :
    resMap h' (D s) = D' (resMap h' s) := by
  have := eq_of_etale (resMap (le_top : W ≤ ⊤)) (resMap h')
    (etale_res (isAffineOpen_top X) hW le_top)
    ((resMap h').toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (D'.toLinearMap.toAddMonoidHom.comp (resMap h').toAddMonoidHom)
    (fun x y => by simp [D.leibniz])
    (fun x y => by simp [D'.leibniz])
    (fun a => by
      show resMap h' (D (resMap le_top a)) = D' (resMap h' (resMap le_top a))
      rw [hD, resMap_comp, resMap_comp]
      exact (hD' a).symm)
  exact DFunLike.congr_fun this s

/-- `t` is the extension of the section `s ∈ Γ(X, W)`: on every affine open `W' ⊆ W` the
restriction of `t` is the value of the extension of `d` to `W'` on the restriction of `s`. -/
private def ExtRel (W : X.Opens) (s t : Γ(X, W)) : Prop :=
  ∀ (W' : X.Opens) (_ : IsAffineOpen W') (h1 : W' ≤ W) (D : Derivation ℤ Γ(X, W') Γ(X, W')),
    IsExt d W' D → resMap h1 t = D (resMap h1 s)

private theorem extRel_unique {W : X.Opens} {s t t' : Γ(X, W)}
    (h : ExtRel d W s t) (h' : ExtRel d W s t') : t = t' := by
  refine ext_of_local fun y hy => ?_
  obtain ⟨W', hW', hyW', hW'W⟩ := exists_affine_nhd X hy
  obtain ⟨D, hD⟩ := exists_isExt d hW'
  exact ⟨W', hW'W, hyW', by rw [h W' hW' hW'W D hD, h' W' hW' hW'W D hD]⟩

private theorem extRel_exists (W : X.Opens) (s : Γ(X, W)) : ∃ t, ExtRel d W s t := by
  have : ∀ x : W, ∃ W' : X.Opens, IsAffineOpen W' ∧ (x : X) ∈ W' ∧ W' ≤ W := fun x =>
    exists_affine_nhd X x.2
  choose W' hW' hx hWW using this
  have hD : ∀ x : W, ∃ D, IsExt d (W' x) D := fun x => exists_isExt d (hW' x)
  choose D hD using hD
  let sf : ∀ x : W, Γ(X, W' x) := fun x => D x (resMap (hWW x) s)
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf W' sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro z hz
    obtain ⟨W'', hW'', hzW'', hW''le⟩ := exists_affine_nhd X hz
    refine ⟨W'', hW''le, hzW'', ?_⟩
    obtain ⟨E, hE⟩ := exists_isExt d hW''
    rw [resMap_comp, resMap_comp]
    simp only [sf]
    rw [isExt_res_apply d (hW' x) (hW''le.trans inf_le_left) (hD x) hE,
      isExt_res_apply d (hW' y) (hW''le.trans inf_le_right) (hD y) hE, resMap_comp, resMap_comp]
  obtain ⟨t, ht'⟩ : ∃ t : Γ(X, W), ∀ x, resMap (hWW x) t = sf x := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W' W
      (fun x => homOfLE (hWW x)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun W'' hW'' h1 D' hD' => ?_⟩
  apply ext_of_local
  intro z hz
  obtain ⟨W₃, hW₃, hzW₃, hW₃le⟩ :=
    exists_affine_nhd X (O := W'' ⊓ W' ⟨z, h1 hz⟩) (x := z) ⟨hz, hx ⟨z, h1 hz⟩⟩
  refine ⟨W₃, hW₃le.trans inf_le_left, hzW₃, ?_⟩
  obtain ⟨E, hE⟩ := exists_isExt d hW₃
  rw [resMap_comp, isExt_res_apply d hW'' (hW₃le.trans inf_le_left) hD' hE, resMap_comp]
  have : resMap (hW₃le.trans inf_le_left |>.trans h1) t =
      resMap (hW₃le.trans inf_le_right) (resMap (hWW ⟨z, h1 hz⟩) t) := by
    rw [resMap_comp]
  rw [this, ht']
  simp only [sf]
  rw [isExt_res_apply d (hW' _) (hW₃le.trans inf_le_right) (hD _) hE, resMap_comp]

private theorem exists_unique_extRel (W : X.Opens) (s : Γ(X, W)) : ∃! t, ExtRel d W s t := by
  obtain ⟨t, ht⟩ := extRel_exists d W s
  exact ⟨t, ht, fun t' h' => extRel_unique d h' ht⟩

/-- The extension of `d` to the open `W`. -/
private noncomputable def extAt (W : X.Opens) (s : Γ(X, W)) : Γ(X, W) :=
  (exists_unique_extRel d W s).exists.choose

private theorem extRel_extAt (W : X.Opens) (s : Γ(X, W)) : ExtRel d W s (extAt d W s) :=
  (exists_unique_extRel d W s).exists.choose_spec

private theorem eq_extAt_of_extRel {W : X.Opens} {s t : Γ(X, W)} (h : ExtRel d W s t) :
    t = extAt d W s :=
  extRel_unique d h (extRel_extAt d W s)

private theorem extAt_add (W : X.Opens) (s₁ s₂ : Γ(X, W)) :
    extAt d W (s₁ + s₂) = extAt d W s₁ + extAt d W s₂ := by
  symm
  apply eq_extAt_of_extRel
  intro W' hW' h1 D hD
  rw [map_add, map_add, map_add, extRel_extAt d W s₁ W' hW' h1 D hD,
    extRel_extAt d W s₂ W' hW' h1 D hD]

private theorem extAt_mul (W : X.Opens) (s₁ s₂ : Γ(X, W)) :
    extAt d W (s₁ * s₂) = s₁ * extAt d W s₂ + s₂ * extAt d W s₁ := by
  symm
  apply eq_extAt_of_extRel
  intro W' hW' h1 D hD
  rw [map_add, map_mul, map_mul, map_mul, extRel_extAt d W s₁ W' hW' h1 D hD,
    extRel_extAt d W s₂ W' hW' h1 D hD, D.leibniz, smul_eq_mul, smul_eq_mul]

private theorem extAt_res {W W' : X.Opens} (h : W' ≤ W) (s : Γ(X, W)) :
    resMap h (extAt d W s) = extAt d W' (resMap h s) := by
  apply eq_extAt_of_extRel
  intro W'' hW'' h1 D hD
  rw [resMap_comp, resMap_comp]
  exact extRel_extAt d W s W'' hW'' (h1.trans h) D hD

private theorem extAt_apply (W : X.Opens) (a : Γ(X, ⊤)) :
    extAt d W (resMap le_top a) = resMap le_top (d a) := by
  symm
  apply eq_extAt_of_extRel
  intro W' hW' h1 D hD
  rw [resMap_comp, resMap_comp]
  exact (hD a).symm

private theorem extAt_pow_eq_zero (W : X.Opens) {y : Γ(X, W)} (hy : extAt d W y = 0) (n : ℕ) :
    extAt d W (y ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    have := extAt_apply d W 1
    rwa [map_one, d.map_one_eq_zero, map_zero] at this
  | succ n ih => rw [pow_succ, extAt_mul, ih, hy, mul_zero, mul_zero, add_zero]

end Local

section Pullback

variable {X T : Scheme.{u}} [IsAffine X] (d : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)) (g : X ⟶ T)
  (R' : T.affineOpens) (hR : g ⁻¹ᵁ R'.1 = ⊤)

/-- The extension of a derivation killing `g^* Γ(T, R')` kills the pull-back of every local
section of `𝒪_T`. -/
private theorem extAt_app_eq_zero (hd : ∀ s : Γ(T, R'.1), d (g.appLE R'.1 ⊤ hR.ge s) = 0)
    (V : T.Opens) (b : Γ(T, V)) : extAt d (g ⁻¹ᵁ V) (g.app V b) = 0 := by
  apply ext_of_local
  intro x hx
  have hxR : x ∈ g ⁻¹ᵁ R'.1 := by rw [hR]; trivial
  obtain ⟨c, hcV, hxc⟩ := R'.2.exists_basicOpen_le (V := V) ⟨g x, hx⟩ hxR
  have hle : T.basicOpen c ≤ V := hcV
  have hW : g ⁻¹ᵁ T.basicOpen c ≤ g ⁻¹ᵁ V := g.preimage_mono hle
  refine ⟨g ⁻¹ᵁ T.basicOpen c, hW, hxc, ?_⟩
  rw [extAt_res d hW, map_zero]
  have e1 : resMap hW (g.app V b) =
      g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl (resMap hle b) := by
    rw [Scheme.Hom.app_eq_appLE, resMap_appLE, appLE_resMap]
  rw [e1]
  haveI := R'.2.isLocalization_basicOpen c
  obtain ⟨⟨b0, ⟨_, n, rfl⟩⟩, hb0⟩ := IsLocalization.surj (Submonoid.powers c) (resMap hle b)
  have hb0' : resMap hle b * (resMap (T.basicOpen_le c) c) ^ n = resMap (T.basicOpen_le c) b0 := by
    rwa [map_pow] at hb0
  have key : ∀ a : Γ(T, R'.1), g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl
      (resMap (T.basicOpen_le c) a) = resMap le_top (g.appLE R'.1 ⊤ hR.ge a) := fun a => by
    rw [appLE_resMap, resMap_appLE]
  have hz : ∀ a : Γ(T, R'.1), extAt d (g ⁻¹ᵁ T.basicOpen c)
      (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl (resMap (T.basicOpen_le c) a)) = 0 :=
    fun a => by rw [key, extAt_apply, hd, map_zero]
  have hG := congrArg (fun z => (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl).hom z) hb0'
  simp only [map_mul, map_pow] at hG
  have h1 : extAt d (g ⁻¹ᵁ T.basicOpen c)
      (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl (resMap hle b) *
        (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl (resMap (T.basicOpen_le c) c)) ^ n)
      = 0 := by
    rw [hG, hz]
  rw [extAt_mul, extAt_pow_eq_zero d _ (hz c), mul_zero, zero_add] at h1
  have hu : IsUnit (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl
      (resMap (T.basicOpen_le c) c)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Γ(T, T.basicOpen c)) c).map
      (g.appLE (T.basicOpen c) (g ⁻¹ᵁ T.basicOpen c) le_rfl).hom
  exact ((hu.pow n).mul_right_eq_zero).mp h1

end Pullback

section Uniqueness

variable {C : Type*} [Category C] {X : Scheme.{u}} [IsAffine X] {S : Cᵒᵖ ⥤ CommRingCat}
  {F : C ⥤ X.Opens} {ψ : S ⟶ F.op ⋙ X.presheaf}

/-- A derivation of `𝒪_X` in the sense of presheaves of modules, as a family of `ℤ`-derivations
of the rings of sections. -/
private noncomputable def derAt (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation ψ)
    (V : X.Opens) : Derivation ℤ Γ(X, V) Γ(X, V) :=
  Derivation.mk' (δ.d (X := op V)).toIntLinearMap (fun a b => δ.d_mul (X := op V) a b)

/-- A derivation of `𝒪_X` is the extension of its value on `Γ(X, ⊤)`. -/
private theorem eq_extAt (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation ψ)
    (O : X.Opens) (s : Γ(X, O)) : δ.d (X := op O) s = extAt (derAt δ ⊤) O s := by
  refine eq_extAt_of_extRel _ ?_
  intro W' hW' h1 D hD
  have hres : resMap h1 (δ.d (X := op O) s) = δ.d (X := op W') (resMap h1 s) :=
    (δ.d_map (homOfLE h1).op s).symm
  have hext : IsExt (derAt δ ⊤) W' (derAt δ W') := by
    intro a
    show δ.d (X := op W') (resMap le_top a) = resMap le_top (δ.d (X := op ⊤) a)
    exact δ.d_map (homOfLE le_top).op a
  rw [hres, isExt_unique _ hW' hD hext]
  rfl

end Uniqueness

section Ideal

variable {X : Scheme.{u}}

private theorem resMap_top_apply (x : Γ(X, ⊤)) : resMap (le_refl (⊤ : X.Opens)) x = x := by
  simp [resMap]

private theorem resMap_top_eq : resMap (le_refl (⊤ : X.Opens)) = RingHom.id Γ(X, ⊤) :=
  RingHom.ext resMap_top_apply

end Ideal

end Scheme

end AffineSectionsAux

open AffineSectionsAux

/-- **Derivations of the structure sheaf of an affine scheme.** Let `X` be an affine scheme and
`g : X ⟶ T` a morphism with `g⁻¹(R') = X` for an affine open `R' ⊆ T`. Then
1. a derivation `δ` of `𝒪_X` relative to `g` is determined by its value on `Γ(X, ⊤)`;
2. every derivation `d` of `Γ(X, ⊤)` vanishing on `g^* Γ(T, R')` is the value on `Γ(X, ⊤)` of a
   derivation of `𝒪_X` relative to `g`, that is, one killing the pull-backs of all local sections
   of `𝒪_T`;
3. for an ideal `J ⊆ Γ(X, ⊤)`, a derivation `δ` of `𝒪_X` relative to `g` preserves the associated
   ideal sheaf `J̃` if and only if its value on `Γ(X, ⊤)` maps `J` into `J`. -/
@[mmp "lem_tzn1_submanifold_derivations_lift_affine_sections"]
public theorem derivation_correspondence_of_isAffine {X T : Scheme.{u}} [IsAffine X] (g : X ⟶ T)
    (R' : T.affineOpens) (hR : g ⁻¹ᵁ R'.1 = ⊤) :
    (∀ δ δ' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c,
        (∀ a : Γ(X, ⊤), δ.d (X := op ⊤) a = δ'.d (X := op ⊤) a) → δ = δ') ∧
      (∀ d : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤), (∀ s : Γ(T, R'.1), d (g.appLE R'.1 ⊤ hR.ge s) = 0) →
        ∃ δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c,
          ∀ a : Γ(X, ⊤), δ.d (X := op ⊤) a = d a) ∧
      ∀ (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (J : Ideal Γ(X, ⊤)),
        IsLogDerivation (Scheme.IdealSheafData.ofIdealTop J) δ ↔
          ∀ a ∈ J, δ.d (X := op ⊤) a ∈ J := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ δ' h
    apply PresheafOfModulesOfCommRing.Derivation.ext
    ext Y s
    show δ.d (X := op Y.unop) s = δ'.d (X := op Y.unop) s
    have hd : derAt δ ⊤ = derAt δ' ⊤ := Derivation.ext h
    rw [eq_extAt δ, eq_extAt δ', hd]
  · intro d hd
    refine ⟨{ d := fun {Y} => AddMonoidHom.mk' (extAt d Y.unop) (extAt_add d Y.unop)
              d_mul := fun {Y} a b => extAt_mul d Y.unop a b
              d_map := fun {Y Z} f x => (extAt_res d (leOfHom f.unop) x).symm
              d_app := fun {Y} a => ?_ }, ?_⟩
    · exact extAt_app_eq_zero d g R' hR hd Y.unop a
    · intro a
      show extAt d ⊤ a = d a
      have := extAt_apply d ⊤ a
      rwa [resMap_top_apply, resMap_top_apply] at this
  · intro δ J
    constructor
    · intro h a ha
      have h1 := h ⟨⊤, isAffineOpen_top X⟩ (resMap le_top a) (by
        rw [Scheme.IdealSheafData.ofIdealTop_ideal]
        exact Ideal.mem_map_of_mem _ ha)
      rw [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
      change δ.d (X := op ⊤) (resMap (le_refl ⊤) a) ∈ Ideal.map (resMap (le_refl ⊤)) J at h1
      rwa [resMap_top_eq, Ideal.map_id, RingHom.id_apply] at h1
    · intro h V a ha
      rw [Scheme.IdealSheafData.ofIdealTop_ideal] at ha ⊢
      change derAt δ V.1 a ∈ _
      refine Submodule.span_induction (p := fun x _ =>
        derAt δ V.1 x ∈ Ideal.map (resMap (le_top : V.1 ≤ ⊤)) J) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨j, hj, rfl⟩
        have e : derAt δ V.1 (resMap le_top j) = resMap le_top (derAt δ ⊤ j) :=
          δ.d_map (homOfLE (le_top : V.1 ≤ ⊤)).op j
        rw [e]
        exact Ideal.mem_map_of_mem _ (h j hj)
      · rw [map_zero]
        exact Ideal.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact Ideal.add_mem _ hx hy
      · intro r x hx hdx
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hdx) (Ideal.mul_mem_right _ _ hx)

end MMP
