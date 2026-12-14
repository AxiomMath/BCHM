module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
# The Segre morphism of a finite product of projective spaces

Let `k` be a field, `S` a finite type and `ι` a type of homogeneous coordinates, and let
`(ℙ^ι_k)^S` be the fibre product over `Spec k` of copies `ℙ^ι_k = Proj k[x_{γ,j} : j ∈ ι]`,
`γ ∈ S`, with projections `pr_γ`. Put `Λ = S → ι` and `ℙ^Λ_k = Proj k[y_I : I ∈ Λ]`, and for
`I ∈ Λ` let `U_I = ⋂_γ pr_γ⁻¹ D₊(x_{γ, I γ})`. There is a morphism `s : (ℙ^ι_k)^S ⟶ ℙ^Λ_k` with
`s⁻¹ D₊(y_I) = U_I` and `s^*(y_K / y_I) = ∏_γ x_{γ, K γ} / x_{γ, I γ}` on `U_I` for all
`I, K ∈ Λ`: the Segre morphism, `[x_γ]_γ ↦ [∏_γ x_{γ, I γ}]_I`.

## Main results

* `exists_segre_morphism`: the Segre morphism exists.

## Implementation notes

* [J. Włodarczyk, *Cobordant blow-ups*] works over `ℂ` with `ι = {0, …, M}` and `S` nonempty;
  here `k` is any field, `ι` any type and `S` any finite type. For `S` empty the fibre product is
  `Spec k`, `Λ` is a point and the Segre morphism `s` still exists.
* The fibre product is the wide pullback `widePullback (Spec k) (fun _ : S => ℙ^ι_k) _` of the
  structure morphisms, with projections `WidePullback.π`.
* On `U_I` the morphism is `Proj.fromOfGlobalSections` of the ring map
  `k[y] → Γ(U_I)`, `y_K ↦ ∏_γ x_{γ, K γ} / x_{γ, I γ}`. Two such ring maps give the same morphism
  when they differ in each degree `d` by the `d`-th power of a unit, and on `U_I ∩ U_{I'}` the
  unit is `∏_γ x_{γ, I' γ} / x_{γ, I γ}`; this lets the morphisms on the `U_I` glue.
* The fraction `y_K / y_I` is the degree-zero element `HomogeneousLocalization.Away.mk _ _ 1 y_K _`
  of `k[y]_{(y_I)}`, viewed as a section over `D₊(y_I)` through `Proj.awayToSection`; pullbacks
  of sections followed by restriction to `U_I` are written with `Scheme.Hom.appLE`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace MMP.Mori

section ProjGlue

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}}

private theorem core_basicOpen (x : Γ(X, ⊤)) (γ : Γ(X, ⊤)) :
    ((X.isoOfEq (Scheme.toSpecΓ_preimage_basicOpen X x)).inv ≫
      (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen x) ≫ (basicOpenIsoSpecAway x).hom).appTop
      ((Scheme.ΓSpecIso _).inv (algebraMap Γ(X, ⊤) (Localization.Away x) γ)) =
    ((X.basicOpen x).ι.appTop) γ := by
  have h1 : (basicOpenIsoSpecAway x).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x))) =
      Scheme.Opens.ι (X := Spec Γ(X, ⊤)) (PrimeSpectrum.basicOpen x) := by
    simp [basicOpenIsoSpecAway]
  have h2 := congrArg Scheme.Hom.appTop h1
  rw [Scheme.Hom.comp_appTop] at h2
  have h3 := morphismRestrict_ι X.toSpecΓ (PrimeSpectrum.basicOpen x)
  have h4 := congrArg Scheme.Hom.appTop h3
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h4
  have h5 := Scheme.isoOfEq_inv_ι X (Scheme.toSpecΓ_preimage_basicOpen X x)
  have h5' := congrArg Scheme.Hom.appTop h5
  rw [Scheme.Hom.comp_appTop] at h5'
  have hn := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))
  simp only [Scheme.Hom.comp_appTop]
  have hn' := ConcreteCategory.congr_hom hn γ
  have h2' := ConcreteCategory.congr_hom h2 ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ)
  have h4' := ConcreteCategory.congr_hom h4 ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ)
  have h5'' := ConcreteCategory.congr_hom h5' γ
  have e1 : (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away x))).inv
      (algebraMap Γ(X, ⊤) (Localization.Away x) γ) =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))).appTop
        ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ) := hn'
  have e3 : (Scheme.ΓSpecIso Γ(X, ⊤)).hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ) = γ := by simp
  have h4'' : (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen x).appTop
      ((Scheme.Opens.ι (X := Spec Γ(X, ⊤)) (PrimeSpectrum.basicOpen x)).appTop
        ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ)) =
      (X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen x).ι.appTop γ := by
    refine h4'.trans ?_
    exact congrArg _ e3
  have h2'' : (basicOpenIsoSpecAway x).hom.appTop
      ((Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))).appTop
        ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ)) =
      (Scheme.Opens.ι (X := Spec Γ(X, ⊤)) (PrimeSpectrum.basicOpen x)).appTop
        ((Scheme.ΓSpecIso Γ(X, ⊤)).inv γ) := h2'
  have h5''' : (X.isoOfEq (Scheme.toSpecΓ_preimage_basicOpen X x)).inv.appTop
      ((X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen x).ι.appTop γ) = (X.basicOpen x).ι.appTop γ := h5''
  show (X.isoOfEq (Scheme.toSpecΓ_preimage_basicOpen X x)).inv.appTop
    ((X.toSpecΓ ∣_ PrimeSpectrum.basicOpen x).appTop ((basicOpenIsoSpecAway x).hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away x))).inv
        (algebraMap Γ(X, ⊤) (Localization.Away x) γ)))) = _
  rw [e1, h2'', h4'', h5''']

private theorem algebraMap_away_mk {r : A} {n : ℕ} (hr : r ∈ 𝒜 n) (m : ℕ) (a : A)
    (ha : a ∈ 𝒜 (m • n)) :
    algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r)
        (HomogeneousLocalization.Away.mk 𝒜 hr m a ha) * algebraMap A (Localization.Away r) (r ^ m) =
      algebraMap A (Localization.Away r) a := by
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Localization.Away r) a _

private theorem basicOpenIsoSpec_inv_appTop {r : A} {n : ℕ} (hn : 0 < n) (hr : r ∈ 𝒜 n)
    (y : HomogeneousLocalization.Away 𝒜 r) :
    (Proj.basicOpenIsoSpec 𝒜 r hr hn).inv.appTop
      ((Proj.basicOpen 𝒜 r).topIso.inv ((Proj.awayToSection 𝒜 r).hom y)) =
    (Scheme.ΓSpecIso _).inv y := by
  have hT := Proj.basicOpenToSpec_app_top 𝒜 r
  have hT' : (Proj.basicOpenIsoSpec 𝒜 r hr hn).hom.appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 r ≫ (Proj.basicOpen 𝒜 r).topIso.inv := hT
  have hi := congrArg Scheme.Hom.appTop (Proj.basicOpenIsoSpec 𝒜 r hr hn).inv_hom_id
  rw [Scheme.Hom.comp_appTop, hT'] at hi
  have := ConcreteCategory.congr_hom hi ((Scheme.ΓSpecIso _).inv y)
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 r))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 r))).inv y) = y := by simp
  have key : (Proj.basicOpenIsoSpec 𝒜 r hr hn).inv.appTop
      ((Proj.basicOpen 𝒜 r).topIso.inv ((Proj.awayToSection 𝒜 r).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 r))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 r))).inv y)))) =
      (Scheme.ΓSpecIso _).inv y := this.trans (by simp)
  rwa [h3] at key

omit [GradedRing 𝒜] in
private theorem topIso_hom_ι_appTop (U : X.Opens) (γ : Γ(X, ⊤)) :
    U.topIso.hom (U.ι.appTop γ) = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op γ := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem appLE_fromOfGlobalSections (f : A →+* Γ(X, ⊤))
    (hf : Ideal.map f (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤) {r : A} {n : ℕ} (hn : 0 < n)
    (hr : r ∈ 𝒜 n) (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • n)) :
    (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) (X.basicOpen (f r))
        (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr).ge
        ((Proj.awayToSection 𝒜 r).hom (HomogeneousLocalization.Away.mk 𝒜 hr m a ha)) *
      (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (f r)) ^ m =
    X.presheaf.map (homOfLE (X.basicOpen_le _)).op (f a) := by
  have h1 := Proj.fromOfGlobalSections_resLE 𝒜 f hf hn hr
  have h2 := Scheme.Hom.resLE_app_top (Proj.fromOfGlobalSections 𝒜 f hf)
    (U := Proj.basicOpen 𝒜 r) (V := X.basicOpen (f r))
    (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr).ge
  rw [h1] at h2
  have hA : (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) (X.basicOpen (f r))
        (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr).ge =
      (Proj.basicOpen 𝒜 r).topIso.inv ≫
        (Proj.toBasicOpenOfGlobalSections 𝒜 f (rfl : f r = f r) hn hr).appTop ≫
          (X.basicOpen (f r)).topIso.hom := by
    rw [Scheme.Hom.appTop, h2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hA]
  obtain ⟨ψ, hψ, hTB⟩ : ∃ ψ : Localization.Away r →+* Localization.Away (f r),
      (∀ b : A, ψ (algebraMap A _ b) = algebraMap _ _ (f b)) ∧
      Proj.toBasicOpenOfGlobalSections 𝒜 f (rfl : f r = f r) hn hr =
      ((X.isoOfEq (Scheme.toSpecΓ_preimage_basicOpen X (f r))).inv ≫
        (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen (f r)) ≫ (basicOpenIsoSpecAway (f r)).hom) ≫
      Spec.map (CommRingCat.ofHom
        (ψ.comp (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r)))) ≫
      (Proj.basicOpenIsoSpec 𝒜 r hr hn).inv := by
    refine ⟨IsLocalization.map (M := Submonoid.powers r) (T := Submonoid.powers (f r))
      (Localization.Away (f r)) f (by
            rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]),
      fun b => IsLocalization.map_eq _ _, ?_⟩
    unfold Proj.toBasicOpenOfGlobalSections
    rfl
  rw [hTB]
  have hΘ := core_basicOpen (X := X) (f r)
  generalize ((X.isoOfEq (Scheme.toSpecΓ_preimage_basicOpen X (f r))).inv ≫
        (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen (f r)) ≫ (basicOpenIsoSpecAway (f r)).hom) = h₁
    at hΘ ⊢
  set y := HomogeneousLocalization.Away.mk 𝒜 hr m a ha with hy
  let Θ : Localization.Away (f r) →+* Γ(X.basicOpen (f r), ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (f r)))).inv ≫ h₁.appTop).hom
  have hΘ' : ∀ γ, Θ (algebraMap _ _ γ) = (X.basicOpen (f r)).ι.appTop γ := fun γ => hΘ γ
  have hz : ((Proj.basicOpen 𝒜 r).topIso.inv ≫
      (h₁ ≫ Spec.map (CommRingCat.ofHom
        (ψ.comp (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r)))) ≫
          (Proj.basicOpenIsoSpec 𝒜 r hr hn).inv).appTop ≫ (X.basicOpen (f r)).topIso.hom)
        ((Proj.awayToSection 𝒜 r).hom y) =
      (X.basicOpen (f r)).topIso.hom
        (Θ (ψ (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r) y))) := by
    have e1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom
        (ψ.comp (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r))))) y
    change (X.basicOpen (f r)).topIso.hom (h₁.appTop ((Spec.map (CommRingCat.ofHom
        (ψ.comp (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r))))).appTop
          ((Proj.basicOpenIsoSpec 𝒜 r hr hn).inv.appTop
            ((Proj.basicOpen 𝒜 r).topIso.inv ((Proj.awayToSection 𝒜 r).hom y))))) = _
    rw [basicOpenIsoSpec_inv_appTop 𝒜 hn hr y]
    exact congrArg _ (congrArg _ e1.symm)
  rw [hz]
  have hres : ∀ γ, X.presheaf.map (homOfLE (X.basicOpen_le _)).op γ =
      (X.basicOpen (f r)).topIso.hom (Θ (algebraMap _ _ γ)) := fun γ => by
    rw [hΘ']
    exact (topIso_hom_ι_appTop _ γ).symm
  have key : ψ (algebraMap (HomogeneousLocalization.Away 𝒜 r) (Localization.Away r) y) *
      (algebraMap _ _ (f r)) ^ m = algebraMap _ _ (f a) := by
    have := congrArg ψ (algebraMap_away_mk 𝒜 hr m a ha)
    simpa only [map_mul, map_pow, hψ] using this
  rw [hres (f r), hres (f a), ← key]
  simp only [map_mul, map_pow]

/-- A morphism `g : X ⟶ Proj 𝒜` is *given by the ring map `f : A →+* Γ(X, ⊤)`* if `g⁻¹ D₊(r)` is
`D(f r)` and the section `a / r^m` of `D₊(r)` pulls back to `f a / (f r)^m` (stated without
division). -/
private structure IsGlobalSectionsMap (g : X ⟶ Proj 𝒜) (f : A →+* Γ(X, ⊤)) : Prop where
  preimage : ∀ {r : A} {n : ℕ} (_ : 0 < n) (_ : r ∈ 𝒜 n),
    g ⁻¹ᵁ Proj.basicOpen 𝒜 r = X.basicOpen (f r)
  appLE : ∀ {r : A} {n : ℕ} (hn : 0 < n) (hr : r ∈ 𝒜 n) (V : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 r) (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • n)),
    g.appLE (Proj.basicOpen 𝒜 r) V hV
        ((Proj.awayToSection 𝒜 r).hom (HomogeneousLocalization.Away.mk 𝒜 hr m a ha)) *
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f r)) ^ m =
    X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f a)

private theorem eq_of_isGlobalSectionsMap {g g' : X ⟶ Proj 𝒜} {f : A →+* Γ(X, ⊤)}
    (hf : Ideal.map f (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤)
    (hg : IsGlobalSectionsMap 𝒜 g f) (hg' : IsGlobalSectionsMap 𝒜 g' f) : g = g' := by
  refine (Proj.openCoverOfMapIrrelevantEqTop 𝒜 f hf).hom_ext g g' ?_
  rintro ⟨n, r, hn, hr⟩
  change (X.basicOpen (f r)).ι ≫ g = (X.basicOpen (f r)).ι ≫ g'
  have hW : X.basicOpen (f r) ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 r := (hg.preimage hn hr).ge
  have hW' : X.basicOpen (f r) ≤ g' ⁻¹ᵁ Proj.basicOpen 𝒜 r := (hg'.preimage hn hr).ge
  rw [← Scheme.Hom.resLE_comp_ι g hW, ← Scheme.Hom.resLE_comp_ι g' hW']
  congr 1
  haveI : IsAffine (Proj.basicOpen 𝒜 r).toScheme :=
    IsAffine.of_isIso (Proj.basicOpenIsoSpec 𝒜 r hr hn).hom
  refine ext_of_isAffine ?_
  rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, (Proj.awayToSection 𝒜 r).hom y = z :=
    ⟨(Proj.basicOpenIsoAway 𝒜 r hr hn).inv z, by
      have := ConcreteCategory.congr_hom (Proj.basicOpenIsoAway 𝒜 r hr hn).inv_hom_id z
      rwa [Proj.basicOpenIsoAway_hom] at this⟩
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hr y
  have hu : IsUnit (X.presheaf.map (homOfLE (le_top : X.basicOpen (f r) ≤ ⊤)).op (f r)) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace (f r)
  refine ((hu.pow m).mul_left_inj).mp ?_
  rw [hg.appLE hn hr _ hW m a ha, hg'.appLE hn hr _ hW' m a ha]

private theorem isGlobalSectionsMap_fromOfGlobalSections (f : A →+* Γ(X, ⊤))
    (hf : Ideal.map f (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤) :
    IsGlobalSectionsMap 𝒜 (Proj.fromOfGlobalSections 𝒜 f hf) f where
  preimage hn hr := Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr
  appLE {r n} hn hr V hV m a ha := by
    have hW := (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr).ge
    have hVW : V ≤ X.basicOpen (f r) := by
      rw [← Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hn hr]; exact hV
    have e1 := Scheme.Hom.appLE_map (Proj.fromOfGlobalSections 𝒜 f hf) hW
      (homOfLE hVW).op
    have e2 : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op =
        X.presheaf.map (homOfLE (le_top : X.basicOpen (f r) ≤ ⊤)).op ≫
          X.presheaf.map (homOfLE hVW).op := by
      rw [← Functor.map_comp]; rfl
    have := congrArg (X.presheaf.map (homOfLE hVW).op).hom
      (appLE_fromOfGlobalSections 𝒜 f hf hn hr m a ha)
    rw [e2]
    simp only [map_mul, map_pow] at this
    rw [← e1]
    exact this

omit [GradedRing 𝒜] in
private theorem appLE_map_top {Z : Scheme.{u}} (w : Z ⟶ X) (U : X.Opens) (V : Z.Opens)
    (hV : V ≤ w ⁻¹ᵁ U) (γ : Γ(X, ⊤)) :
    w.appLE U V hV (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op γ) =
      Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (w.appTop γ) := by
  have h1 := Scheme.Hom.map_appLE w (U := U) (U' := ⊤) hV (homOfLE le_top).op
  have h2 := Scheme.Hom.appLE_map w (U := ⊤) (V := ⊤) (V' := V) (by simp) (homOfLE le_top).op
  have h3 : w.appLE ⊤ ⊤ (by simp) = w.appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [h3] at h2
  exact (ConcreteCategory.congr_hom h1 γ).trans (ConcreteCategory.congr_hom h2 γ).symm

private theorem IsGlobalSectionsMap.comp {Z : Scheme.{u}} {g : X ⟶ Proj 𝒜} {f : A →+* Γ(X, ⊤)}
    (h : IsGlobalSectionsMap 𝒜 g f) (w : Z ⟶ X) :
    IsGlobalSectionsMap 𝒜 (w ≫ g) (w.appTop.hom.comp f) where
  preimage {r n} hn hr := by
    rw [Scheme.Hom.comp_preimage, h.preimage hn hr]
    exact Scheme.Hom.preimage_basicOpen w (f r)
  appLE {r n} hn hr V hV m a ha := by
    have hV' : V ≤ w ⁻¹ᵁ (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) := hV
    have e1 := Scheme.Hom.appLE_comp_appLE w g (Proj.basicOpen 𝒜 r) (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) V
      le_rfl hV'
    have := congrArg (w.appLE (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) V hV').hom
      (h.appLE hn hr (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl m a ha)
    simp only [map_mul, map_pow] at this
    rw [appLE_map_top, appLE_map_top] at this
    have e2 : (w ≫ g).appLE (Proj.basicOpen 𝒜 r) V hV =
        g.appLE (Proj.basicOpen 𝒜 r) (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl ≫
          w.appLE (g ⁻¹ᵁ Proj.basicOpen 𝒜 r) V hV' := e1.symm
    rw [e2]
    exact this

private theorem IsGlobalSectionsMap.smul_unit {g : X ⟶ Proj 𝒜} {f f' : A →+* Γ(X, ⊤)}
    (h : IsGlobalSectionsMap 𝒜 g f') (u : Γ(X, ⊤)ˣ)
    (hu : ∀ {d : ℕ} {a : A}, a ∈ 𝒜 d → f a = (u : Γ(X, ⊤)) ^ d * f' a) :
    IsGlobalSectionsMap 𝒜 g f where
  preimage {r n} hn hr := by
    rw [h.preimage hn hr, hu hr, Scheme.basicOpen_mul,
      Scheme.basicOpen_of_isUnit _ (u.isUnit.pow n), top_inf_eq]
  appLE {r n} hn hr V hV m a ha := by
    have h' := h.appLE hn hr V hV m a ha
    rw [hu hr, hu ha]
    simp only [map_mul, map_pow, smul_eq_mul]
    rw [← h']
    ring

private theorem IsGlobalSectionsMap.preimage_inf {g : X ⟶ Proj 𝒜} {U : X.Opens}
    {f : A →+* Γ(X, U)}
    (h : IsGlobalSectionsMap 𝒜 (U.ι ≫ g) (U.topIso.inv.hom.comp f)) {r : A} {n : ℕ}
    (hn : 0 < n) (hr : r ∈ 𝒜 n) :
    g ⁻¹ᵁ Proj.basicOpen 𝒜 r ⊓ U = X.basicOpen (f r) := by
  have := h.preimage hn hr
  rw [Scheme.Hom.comp_preimage] at this
  have e := congrArg (U.ι ''ᵁ ·) this
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Scheme.Opens.ι_image_basicOpen] at e
  rw [inf_comm, e]
  rw [RingHom.comp_apply, Scheme.Opens.topIso_inv]
  erw [Scheme.basicOpen_res]
  erw [Scheme.Opens.ι_image_top]
  exact inf_eq_right.mpr (X.basicOpen_le _)

private theorem IsGlobalSectionsMap.appLE_open {g : X ⟶ Proj 𝒜} {U : X.Opens}
    {f : A →+* Γ(X, U)}
    (h : IsGlobalSectionsMap 𝒜 (U.ι ≫ g) (U.topIso.inv.hom.comp f)) {r : A} {n : ℕ}
    (hn : 0 < n) (hr : r ∈ 𝒜 n) (hV : U ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 r) (m : ℕ) (a : A)
    (ha : a ∈ 𝒜 (m • n)) :
    g.appLE (Proj.basicOpen 𝒜 r) U hV
        ((Proj.awayToSection 𝒜 r).hom (HomogeneousLocalization.Away.mk 𝒜 hr m a ha)) *
      (f r) ^ m = f a := by
  have hV' : (⊤ : (U : Scheme).Opens) ≤ (U.ι ≫ g) ⁻¹ᵁ Proj.basicOpen 𝒜 r := by
    rw [Scheme.Hom.comp_preimage]
    intro x _
    exact hV x.2
  have := h.appLE hn hr ⊤ hV' m a ha
  have e1 := Scheme.Hom.appLE_comp_appLE U.ι g (Proj.basicOpen 𝒜 r) U ⊤ hV
    (by simp [Scheme.Opens.ι_preimage_self])
  have e2 : U.ι.appLE U ⊤ (by simp [Scheme.Opens.ι_preimage_self]) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have hid : ∀ x : Γ(U, ⊤),
      (U : Scheme).presheaf.map (homOfLE (le_top : (⊤ : (U : Scheme).Opens) ≤ ⊤)).op x = x := by
    intro x
    have : (homOfLE (le_top : (⊤ : (U : Scheme).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
    rw [this, CategoryTheory.Functor.map_id]
    rfl
  have e3 : (U.ι ≫ g).appLE (Proj.basicOpen 𝒜 r) ⊤ hV' =
      g.appLE (Proj.basicOpen 𝒜 r) U hV ≫ U.topIso.inv := by
    rw [← e2]; exact e1.symm
  simp only [hid] at this
  rw [e3] at this
  have h4 : U.topIso.inv (g.appLE (Proj.basicOpen 𝒜 r) U hV
      ((Proj.awayToSection 𝒜 r).hom (HomogeneousLocalization.Away.mk 𝒜 hr m a ha)) * (f r) ^ m) =
      U.topIso.inv (f a) := by
    simp only [RingHom.comp_apply, ConcreteCategory.comp_apply, map_mul, map_pow] at this ⊢
    exact this
  exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).1 h4

omit [GradedRing 𝒜] in
private theorem appTop_topIso_inv {Z : Scheme.{u}} (U : X.Opens) (p : Z ⟶ (U : Scheme.{u}))
    (γ : Γ(X, U)) :
    p.appTop (U.topIso.inv γ) = (p ≫ U.ι).appLE U ⊤ (by simp [Scheme.Opens.ι_preimage_self]) γ := by
  have e1 := Scheme.Hom.appLE_comp_appLE p U.ι U ⊤ ⊤ (by simp [Scheme.Opens.ι_preimage_self])
    (by simp)
  have e2 : U.ι.appLE U ⊤ (by simp [Scheme.Opens.ι_preimage_self]) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have h3 : p.appLE ⊤ ⊤ (by simp) = p.appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [← e1, e2, h3]
  rfl

omit [GradedRing 𝒜] in
private theorem appLE_congr_hom {Z : Scheme.{u}} {c c' : Z ⟶ X} (h : c = c') (U : X.Opens)
    (V : Z.Opens) (e : V ≤ c ⁻¹ᵁ U) :
    c.appLE U V e = c'.appLE U V (h ▸ e) := by
  subst h; rfl

private theorem glue_agree (U V : X.Opens) (fU : A →+* Γ(X, U)) (fV : A →+* Γ(X, V))
    (hfU : Ideal.map (U.topIso.inv.hom.comp fU) (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤)
    (hfV : Ideal.map (V.topIso.inv.hom.comp fV) (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤)
    (u : Γ(X, U ⊓ V)ˣ)
    (hu : ∀ {d : ℕ} {a : A}, a ∈ 𝒜 d →
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (fU a) =
        (u : Γ(X, U ⊓ V)) ^ d * X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (fV a)) :
    pullback.fst U.ι V.ι ≫ Proj.fromOfGlobalSections 𝒜 (U.topIso.inv.hom.comp fU) hfU =
      pullback.snd U.ι V.ι ≫ Proj.fromOfGlobalSections 𝒜 (V.topIso.inv.hom.comp fV) hfV := by
  have hc : pullback.fst U.ι V.ι ≫ U.ι = pullback.snd U.ι V.ι ≫ V.ι := pullback.condition
  have hle : (⊤ : (pullback U.ι V.ι : Scheme.{u}).Opens) ≤
      (pullback.fst U.ι V.ι ≫ U.ι) ⁻¹ᵁ (U ⊓ V) := by
    intro x _
    refine ⟨?_, ?_⟩
    · exact ((pullback.fst U.ι V.ι) x).2
    · rw [hc]; exact ((pullback.snd U.ι V.ι) x).2
  let ψ : Γ(X, U ⊓ V) →+* Γ((pullback U.ι V.ι : Scheme.{u}), ⊤) :=
    ((pullback.fst U.ι V.ι ≫ U.ι).appLE (U ⊓ V) ⊤ hle).hom
  have hl : ∀ γ : Γ(X, U), (pullback.fst U.ι V.ι).appTop (U.topIso.inv γ) =
      ψ (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op γ) := by
    intro γ
    rw [appTop_topIso_inv]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (pullback.fst U.ι V.ι ≫ U.ι)
      (U := U ⊓ V) (U' := U) hle (homOfLE inf_le_left).op) γ).symm
  have hr : ∀ γ : Γ(X, V), (pullback.snd U.ι V.ι).appTop (V.topIso.inv γ) =
      ψ (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op γ) := by
    intro γ
    rw [appTop_topIso_inv, appLE_congr_hom hc.symm]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (pullback.fst U.ι V.ι ≫ U.ι)
      (U := U ⊓ V) (U' := V) hle (homOfLE inf_le_right).op) γ).symm
  have hA := IsGlobalSectionsMap.comp 𝒜 (isGlobalSectionsMap_fromOfGlobalSections 𝒜 _ hfU)
    (pullback.fst U.ι V.ι)
  have hB := IsGlobalSectionsMap.comp 𝒜 (isGlobalSectionsMap_fromOfGlobalSections 𝒜 _ hfV)
    (pullback.snd U.ι V.ι)
  have hB' := hB.smul_unit 𝒜 (f := (pullback.fst U.ι V.ι).appTop.hom.comp
      (U.topIso.inv.hom.comp fU)) (Units.map (ψ : Γ(X, U ⊓ V) →* _) u) (by
    intro d a ha
    simp only [RingHom.comp_apply]
    rw [hl, hr, hu ha, map_mul, map_pow]
    rfl)
  refine eq_of_isGlobalSectionsMap 𝒜 ?_ hA hB'
  rw [← Ideal.map_map, hfU, Ideal.map_top]

omit [GradedRing 𝒜] in
private theorem val_mapId_mk [GradedRing 𝒜] {a c : A} (ha : a ∈ 𝒜 1) (hc : c ∈ 𝒜 1)
    (p : Ideal A) [p.IsPrime] (hap : Submonoid.powers a ≤ p.primeCompl) :
    (HomogeneousLocalization.mapId 𝒜 hap (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc)).val =
      Localization.mk c ⟨a ^ 1, hap ⟨1, rfl⟩⟩ := by
  unfold HomogeneousLocalization.mapId HomogeneousLocalization.Away.mk
  erw [HomogeneousLocalization.map_mk]
  rw [HomogeneousLocalization.val_mk]
  rfl

private theorem atPrime_mapId_mul {a b c : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 1)
    (p : Ideal A) [p.IsPrime] (hap : Submonoid.powers a ≤ p.primeCompl)
    (hbp : Submonoid.powers b ≤ p.primeCompl) :
    HomogeneousLocalization.mapId 𝒜 hap (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc) =
      HomogeneousLocalization.mapId 𝒜 hap (HomogeneousLocalization.Away.mk 𝒜 ha 1 b hb) *
      HomogeneousLocalization.mapId 𝒜 hbp (HomogeneousLocalization.Away.mk 𝒜 hb 1 c hc) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_mapId_mk, val_mapId_mk, val_mapId_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

/-- On `D₊(a) ⊓ D₊(b)`, `c / a = (b / a) * (c / b)`. -/
private theorem away_res_mul {a b c : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 1) :
    (AlgebraicGeometry.Proj 𝒜).presheaf.map
      (homOfLE (inf_le_left : Proj.basicOpen 𝒜 a ⊓ Proj.basicOpen 𝒜 b ≤ Proj.basicOpen 𝒜 a)).op
      ((Proj.awayToSection 𝒜 a).hom (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc)) =
    (AlgebraicGeometry.Proj 𝒜).presheaf.map
      (homOfLE (inf_le_left : Proj.basicOpen 𝒜 a ⊓ Proj.basicOpen 𝒜 b ≤ Proj.basicOpen 𝒜 a)).op
      ((Proj.awayToSection 𝒜 a).hom (HomogeneousLocalization.Away.mk 𝒜 ha 1 b hb)) *
    (AlgebraicGeometry.Proj 𝒜).presheaf.map
      (homOfLE (inf_le_right : Proj.basicOpen 𝒜 a ⊓ Proj.basicOpen 𝒜 b ≤ Proj.basicOpen 𝒜 b)).op
      ((Proj.awayToSection 𝒜 b).hom (HomogeneousLocalization.Away.mk 𝒜 hb 1 c hc)) := by
  refine TopCat.Presheaf.section_ext (AlgebraicGeometry.Proj 𝒜).sheaf _ _ _ ?_
  intro x hx
  have hxa := hx.1
  have hxb := hx.2
  haveI := x.isPrime
  have gres : ∀ {U V : (AlgebraicGeometry.Proj 𝒜).Opens} (i : U ⟶ V) (hU : x ∈ U)
      (s : Γ(AlgebraicGeometry.Proj 𝒜, V)),
      (AlgebraicGeometry.Proj 𝒜).sheaf.presheaf.germ U x hU
        ((AlgebraicGeometry.Proj 𝒜).presheaf.map i.op s) =
      (AlgebraicGeometry.Proj 𝒜).sheaf.presheaf.germ V x (leOfHom i hU) s := fun i hU s =>
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res (AlgebraicGeometry.Proj 𝒜).sheaf.presheaf i x hU) s
  have hap : Submonoid.powers a ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr hxa
  have hbp : Submonoid.powers b ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr hxb
  have g1 := fun (y : HomogeneousLocalization.Away 𝒜 a) =>
    ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 a x hxa) y
  have g2 := fun (y : HomogeneousLocalization.Away 𝒜 b) =>
    ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 b x hxb) y
  have e := atPrime_mapId_mul 𝒜 ha hb hc x.asHomogeneousIdeal.toIdeal hap hbp
  refine (gres _ _ _).trans ?_
  refine Eq.trans ?_ (map_mul _ _ _).symm
  rw [gres, gres]
  refine (g1 _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) (g1 _) (g2 _)).symm
  exact (congrArg (Proj.stalkIso' 𝒜 x).symm e).trans (map_mul _ _ _)

/-- The non-vanishing locus of `c / a` on `D₊(a)` lies in `D₊(c)`. -/
private theorem basicOpen_awayToSection_le {a c : A} (ha : a ∈ 𝒜 1) (hc : c ∈ 𝒜 1) :
    (AlgebraicGeometry.Proj 𝒜).basicOpen
        ((Proj.awayToSection 𝒜 a).hom (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc)) ≤
      Proj.basicOpen 𝒜 c := by
  intro x hx
  have hxa : x ∈ Proj.basicOpen 𝒜 a := (Scheme.basicOpen_le _ _) hx
  haveI := x.isPrime
  have hap : Submonoid.powers a ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr hxa
  have h1 := (Scheme.mem_basicOpen _ _ x hxa).1 hx
  have g1 := ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 a x hxa)
    (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc)
  have h2 : IsUnit ((Proj.stalkIso' 𝒜 x).symm (HomogeneousLocalization.mapId 𝒜 hap
      (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc))) :=
    Eq.mp (congrArg IsUnit g1) h1
  have h3 : IsUnit (HomogeneousLocalization.mapId 𝒜 hap
      (HomogeneousLocalization.Away.mk 𝒜 ha 1 c hc)) :=
    (MulEquiv.isUnit_map (Proj.stalkIso' 𝒜 x).symm.toMulEquiv).mp h2
  have h4 := (HomogeneousLocalization.isUnit_iff_isUnit_val 𝒜 _ _).mpr h3
  rw [val_mapId_mk, Localization.mk_eq_mk'] at h4
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)
    x.asHomogeneousIdeal.toIdeal c _).mp h4

/-- Gluing morphisms to `Proj 𝒜` given on an open cover by ring maps `f i : A →+* Γ(X, U i)`
that differ on overlaps by a unit scaling in each degree. -/
private theorem exists_glue_proj {J : Type*} (U : J → X.Opens) (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, A →+* Γ(X, U i))
    (hf : ∀ i, Ideal.map ((U i).topIso.inv.hom.comp (f i))
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤)
    (u : ∀ i j, Γ(X, U i ⊓ U j)ˣ)
    (hu : ∀ i j {d : ℕ} {a : A}, a ∈ 𝒜 d →
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (f i a) =
        (u i j : Γ(X, U i ⊓ U j)) ^ d *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (f j a)) :
    ∃ s : X ⟶ Proj 𝒜,
      (∀ i {r : A} {n : ℕ} (_ : 0 < n) (_ : r ∈ 𝒜 n),
        s ⁻¹ᵁ Proj.basicOpen 𝒜 r ⊓ U i = X.basicOpen (f i r)) ∧
      (∀ i {r : A} {n : ℕ} (hn : 0 < n) (hr : r ∈ 𝒜 n) (hV : U i ≤ s ⁻¹ᵁ Proj.basicOpen 𝒜 r)
        (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • n)),
        s.appLE (Proj.basicOpen 𝒜 r) (U i) hV
            ((Proj.awayToSection 𝒜 r).hom (HomogeneousLocalization.Away.mk 𝒜 hr m a ha)) *
          (f i r) ^ m = f i a) := by
  have hcov : TopologicalSpace.IsOpenCover U := hU
  let 𝒰 := X.openCoverOfIsOpenCover U hcov
  have hagree : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫
      Proj.fromOfGlobalSections 𝒜 ((U i).topIso.inv.hom.comp (f i)) (hf i) =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫
      Proj.fromOfGlobalSections 𝒜 ((U j).topIso.inv.hom.comp (f j)) (hf j) :=
    fun i j => glue_agree 𝒜 (U i) (U j) (f i) (f j) (hf i) (hf j) (u i j) (hu i j)
  refine ⟨𝒰.glueMorphisms (fun i => Proj.fromOfGlobalSections 𝒜
    ((U i).topIso.inv.hom.comp (f i)) (hf i)) hagree, ?_, ?_⟩
  all_goals
    intro i
    have hι : (U i).ι ≫ 𝒰.glueMorphisms (fun i => Proj.fromOfGlobalSections 𝒜
        ((U i).topIso.inv.hom.comp (f i)) (hf i)) hagree =
        Proj.fromOfGlobalSections 𝒜 ((U i).topIso.inv.hom.comp (f i)) (hf i) :=
      𝒰.ι_glueMorphisms _ hagree i
    have hG : IsGlobalSectionsMap 𝒜 ((U i).ι ≫ 𝒰.glueMorphisms (fun i =>
        Proj.fromOfGlobalSections 𝒜 ((U i).topIso.inv.hom.comp (f i)) (hf i)) hagree)
        ((U i).topIso.inv.hom.comp (f i)) := by
      rw [hι]; exact isGlobalSectionsMap_fromOfGlobalSections 𝒜 _ (hf i)
  · intro r n hn hr
    exact hG.preimage_inf 𝒜 hn hr
  · intro r n hn hr hV m a ha
    exact hG.appLE_open 𝒜 hn hr hV m a ha

omit [GradedRing 𝒜] in
private theorem away_mk_self [GradedRing 𝒜] {a : A} (ha : a ∈ 𝒜 1) :
    HomogeneousLocalization.Away.mk 𝒜 ha 1 a ha = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

end ProjGlue

section MvPoly

private theorem scale_homogeneous {σ : Type*} {k : Type u} [Field k] {R : Type*} [CommRing R]
    (φ φ' : MvPolynomial σ k →+* R) (w : R)
    (hX : ∀ K, φ (MvPolynomial.X K) = w * φ' (MvPolynomial.X K))
    (hC : ∀ t, φ (MvPolynomial.C t) = φ' (MvPolynomial.C t))
    {d : ℕ} {a : MvPolynomial σ k} (ha : a.IsHomogeneous d) : φ a = w ^ d * φ' a := by
  have key : ∀ m : σ →₀ ℕ, φ (MvPolynomial.monomial m 1) =
      w ^ (Finsupp.degree m) * φ' (MvPolynomial.monomial m 1) := by
    intro m
    rw [MvPolynomial.monomial_eq]
    simp only [map_mul, map_one, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod, map_pow, hX,
      mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : Finsupp.degree m = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (ha.coeff_eq_zero hne)
  have : (MvPolynomial.monomial m (a.coeff m)) =
      MvPolynomial.C (a.coeff m) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [this, map_mul, map_mul, hC, key, hdeg]
  ring

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem irrelevant_le_span_X (k : Type u) [Field k] (ι : Type u) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) := by
  intro a ha
  have h0 : GradedRing.proj (MvPolynomial.homogeneousSubmodule ι k) 0 a = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra hcon
  have hm0 : m = 0 := by
    ext i; by_contra hi; exact hcon ⟨i, trivial, hi⟩
  subst hm0
  have h1 : MvPolynomial.homogeneousComponent 0 a = 0 := by
    have : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι k) a 0 : _) :
        MvPolynomial ι k) = MvPolynomial.homogeneousComponent 0 a :=
      MvPolynomial.decomposition.decompose'_apply a 0
    rw [← this]
    exact h0
  have h2 := congrArg (fun p : MvPolynomial ι k => p.coeff 0) h1
  simp only [MvPolynomial.coeff_homogeneousComponent] at h2
  simp at h2
  exact (MvPolynomial.mem_support_iff.mp hm) h2

end MvPoly

section Segre

variable (k : Type u) [Field k] (S : Type) [Fintype S] (ι : Type u)

private theorem mem_iInf_opens {Y : Type*} [TopologicalSpace Y] {S : Type} [Fintype S]
    (U : S → TopologicalSpace.Opens Y) (x : Y) : x ∈ (⨅ γ, U γ) ↔ ∀ γ, x ∈ U γ := by
  rw [← Finset.inf_univ_eq_iInf, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
  simp [Finset.inf_eq_iInf]

/-- The fibre product `(ℙ^ι_k)^S`. -/
private noncomputable abbrev segreP : Scheme.{u} :=
  widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι) (fun _ => ProjSpace.toSpec k ι)

private noncomputable abbrev segrePr (γ : S) : segreP k S ι ⟶ ProjSpace k ι :=
  WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ

private noncomputable abbrev segreD (i : ι) : (ProjSpace k ι).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X i)

private noncomputable abbrev segreU (I : S → ι) : (segreP k S ι).Opens :=
  ⨅ γ, segrePr k S ι γ ⁻¹ᵁ segreD k ι (I γ)

private theorem segreX_mem (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι k) ∈ MvPolynomial.homogeneousSubmodule ι k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

private noncomputable def segreFrac (i j : ι) : Γ(ProjSpace k ι, segreD k ι i) :=
  (Proj.awayToSection (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X i)).hom
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule ι k)
      (segreX_mem k ι i) 1 (MvPolynomial.X j) (segreX_mem k ι j))

private noncomputable def segreCoord (I K : S → ι) (γ : S) :
    Γ(segreP k S ι, segreU k S ι I) :=
  (segrePr k S ι γ).appLE (segreD k ι (I γ)) (segreU k S ι I)
    (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ) (segreFrac k ι (I γ) (K γ))

private theorem segreFrac_self (i : ι) : segreFrac k ι i i = 1 := by
  unfold segreFrac
  rw [away_mk_self, map_one]

private theorem segreCoord_self (I : S → ι) (γ : S) : segreCoord k S ι I I γ = 1 := by
  unfold segreCoord
  rw [segreFrac_self, map_one]

private theorem segreW (I I' : S → ι) (γ : S) :
    segreU k S ι I ⊓ segreU k S ι I' ≤
      segrePr k S ι γ ⁻¹ᵁ (segreD k ι (I γ) ⊓ segreD k ι (I' γ)) :=
  le_inf (inf_le_left.trans (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ))
    (inf_le_right.trans (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ))

private theorem segreCoord_res_left (I I' K : S → ι) (γ : S) :
    (segreP k S ι).presheaf.map
      (homOfLE (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)).op
      (segreCoord k S ι I K γ) =
    (segrePr k S ι γ).appLE (segreD k ι (I γ) ⊓ segreD k ι (I' γ))
      (segreU k S ι I ⊓ segreU k S ι I') (segreW k S ι I I' γ)
      ((ProjSpace k ι).presheaf.map
        (homOfLE (inf_le_left : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I γ))).op
        (segreFrac k ι (I γ) (K γ))) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (segrePr k S ι γ) (segreW k S ι I I' γ)
      (homOfLE (inf_le_left : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I γ))).op)
    (segreFrac k ι (I γ) (K γ))
  have h2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (segrePr k S ι γ) (U := segreD k ι (I γ)) (V := segreU k S ι I)
      (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ)
      (homOfLE (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)).op)
    (segreFrac k ι (I γ) (K γ))
  exact h2.trans h1.symm

private theorem segreCoord_res_right (I I' K : S → ι) (γ : S) :
    (segreP k S ι).presheaf.map
      (homOfLE (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')).op
      (segreCoord k S ι I' K γ) =
    (segrePr k S ι γ).appLE (segreD k ι (I γ) ⊓ segreD k ι (I' γ))
      (segreU k S ι I ⊓ segreU k S ι I') (segreW k S ι I I' γ)
      ((ProjSpace k ι).presheaf.map
        (homOfLE (inf_le_right : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I' γ))).op
        (segreFrac k ι (I' γ) (K γ))) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (segrePr k S ι γ) (segreW k S ι I I' γ)
      (homOfLE (inf_le_right : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I' γ))).op)
    (segreFrac k ι (I' γ) (K γ))
  have h2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (segrePr k S ι γ) (U := segreD k ι (I' γ)) (V := segreU k S ι I')
      (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ)
      (homOfLE (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')).op)
    (segreFrac k ι (I' γ) (K γ))
  exact h2.trans h1.symm

/-- On `U_I ⊓ U_{I'}`: `x_{K γ} / x_{I γ} = (x_{I' γ} / x_{I γ}) * (x_{K γ} / x_{I' γ})`. -/
private theorem segreCoord_trans (I I' K : S → ι) (γ : S) :
    (segreP k S ι).presheaf.map
      (homOfLE (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)).op
      (segreCoord k S ι I K γ) =
    (segreP k S ι).presheaf.map
      (homOfLE (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)).op
      (segreCoord k S ι I I' γ) *
    (segreP k S ι).presheaf.map
      (homOfLE (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')).op
      (segreCoord k S ι I' K γ) := by
  rw [segreCoord_res_left, segreCoord_res_left, segreCoord_res_right, ← map_mul]
  congr 1
  exact away_res_mul (MvPolynomial.homogeneousSubmodule ι k) (segreX_mem k ι (I γ))
    (segreX_mem k ι (I' γ)) (segreX_mem k ι (K γ))

private noncomputable def segreConst : k →+* Γ(segreP k S ι, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (WidePullback.base (fun _ : S => ProjSpace.toSpec k ι)).appTop).hom

private noncomputable def segreRes {U V : (segreP k S ι).Opens} (h : V ≤ U) :
    Γ(segreP k S ι, U) →+* Γ(segreP k S ι, V) :=
  ((segreP k S ι).presheaf.map (homOfLE h).op).hom

private theorem segreRes_comp {U V W : (segreP k S ι).Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (x : Γ(segreP k S ι, U)) :
    segreRes k S ι h₂ (segreRes k S ι h₁ x) = segreRes k S ι (h₂.trans h₁) x := by
  unfold segreRes
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private noncomputable def segreRing (I : S → ι) :
    MvPolynomial (S → ι) k →+* Γ(segreP k S ι, segreU k S ι I) :=
  MvPolynomial.eval₂Hom
    ((segreRes k S ι (le_top : segreU k S ι I ≤ ⊤)).comp (segreConst k S ι))
    (fun K => ∏ γ, segreCoord k S ι I K γ)

private theorem segreRing_X (I K : S → ι) :
    segreRing k S ι I (MvPolynomial.X K) = ∏ γ, segreCoord k S ι I K γ :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem segreRing_C (I : S → ι) (t : k) :
    segreRing k S ι I (MvPolynomial.C t) =
      segreRes k S ι (le_top : segreU k S ι I ≤ ⊤) (segreConst k S ι t) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem segreRing_X_self (I : S → ι) :
    segreRing k S ι I (MvPolynomial.X I) = 1 := by
  rw [segreRing_X]
  exact Finset.prod_eq_one fun γ _ => segreCoord_self k S ι I γ

private theorem segreRes_left_X (I I' K : S → ι) :
    segreRes k S ι (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)
        (segreRing k S ι I (MvPolynomial.X K)) =
      segreRes k S ι (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)
          (segreRing k S ι I (MvPolynomial.X I')) *
        segreRes k S ι (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')
          (segreRing k S ι I' (MvPolynomial.X K)) := by
  simp only [segreRing_X, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun γ _ => ?_
  exact segreCoord_trans k S ι I I' K γ

private theorem segreRes_left_C (I I' : S → ι) (t : k) :
    segreRes k S ι (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)
        (segreRing k S ι I (MvPolynomial.C t)) =
      segreRes k S ι (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')
        (segreRing k S ι I' (MvPolynomial.C t)) := by
  rw [segreRing_C, segreRing_C, segreRes_comp, segreRes_comp]

private noncomputable def segreUnit (I I' : S → ι) :
    Γ(segreP k S ι, segreU k S ι I ⊓ segreU k S ι I')ˣ where
  val := segreRes k S ι (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)
    (segreRing k S ι I (MvPolynomial.X I'))
  inv := segreRes k S ι (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')
    (segreRing k S ι I' (MvPolynomial.X I))
  val_inv := by
    rw [← segreRes_left_X k S ι I I' I, segreRing_X_self, map_one]
  inv_val := by
    rw [mul_comm, ← segreRes_left_X k S ι I I' I, segreRing_X_self, map_one]

private theorem segreRing_scale (I I' : S → ι) {d : ℕ} {a : MvPolynomial (S → ι) k}
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (S → ι) k d) :
    segreRes k S ι (inf_le_left : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I)
        (segreRing k S ι I a) =
      (segreUnit k S ι I I' : Γ(segreP k S ι, segreU k S ι I ⊓ segreU k S ι I')) ^ d *
        segreRes k S ι (inf_le_right : segreU k S ι I ⊓ segreU k S ι I' ≤ segreU k S ι I')
          (segreRing k S ι I' a) :=
  scale_homogeneous ((segreRes k S ι inf_le_left).comp (segreRing k S ι I))
    ((segreRes k S ι inf_le_right).comp (segreRing k S ι I')) _
    (fun K => segreRes_left_X k S ι I I' K) (fun t => segreRes_left_C k S ι I I' t)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ha)

private theorem segreRing_irrelevant (I : S → ι) :
    Ideal.map ((segreU k S ι I).topIso.inv.hom.comp (segreRing k S ι I))
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k)).toIdeal =
      ⊤ := by
  have hmem : (MvPolynomial.X I : MvPolynomial (S → ι) k) ∈
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k)).toIdeal := by
    refine (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule (S → ι) k)
      (segreX_mem k (S → ι) I) (by norm_num)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem) ?_
  rw [RingHom.comp_apply, segreRing_X_self, map_one]
  exact isUnit_one

private theorem segreU_iSup : ⨆ I : S → ι, segreU k S ι I = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : ∀ γ, ∃ i : ι, segrePr k S ι γ z ∈ segreD k ι i := by
    intro γ
    have h := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule ι k)
      (MvPolynomial.X : ι → MvPolynomial ι k) (irrelevant_le_span_X k ι)
    have hmem : segrePr k S ι γ z ∈ (⨆ i : ι, segreD k ι i) := by rw [h]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hmem
  choose I hI using hz
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨I, ?_⟩
  rw [mem_iInf_opens]
  intro γ
  exact hI γ

private theorem segreBasicOpen_le (I I' : S → ι) :
    (segreP k S ι).basicOpen (segreRing k S ι I' (MvPolynomial.X I)) ≤ segreU k S ι I := by
  classical
  rw [segreRing_X]
  refine le_iInf fun γ => ?_
  have h1 : (segreP k S ι).basicOpen (∏ γ', segreCoord k S ι I' I γ') ≤
      (segreP k S ι).basicOpen (segreCoord k S ι I' I γ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ), Scheme.basicOpen_mul]
    exact inf_le_left
  refine h1.trans ?_
  have e : segreCoord k S ι I' I γ = (segreP k S ι).presheaf.map
      (homOfLE (iInf_le (fun γ' => segrePr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ)).op
      ((segrePr k S ι γ).app (segreD k ι (I' γ)) (segreFrac k ι (I' γ) (I γ))) := rfl
  rw [e]
  erw [Scheme.basicOpen_res]
  rw [← Scheme.Hom.preimage_basicOpen]
  exact inf_le_right.trans (Scheme.Hom.preimage_mono (segrePr k S ι γ)
    (basicOpen_awayToSection_le (MvPolynomial.homogeneousSubmodule ι k) (segreX_mem k ι (I' γ))
      (segreX_mem k ι (I γ))))

end Segre

/-- **The Segre morphism.** Let `S` be a finite type and `P = (ℙ^ι_k)^S` the fibre product over
`Spec k` of copies of `ℙ^ι_k = Proj k[x_j : j ∈ ι]`, with projections `pr_γ`. Then there is a
morphism `s : P ⟶ ℙ^{S → ι}_k = Proj k[y_I : I : S → ι]` such that for every `I`,
`s⁻¹ D₊(y_I) = U_I := ⋂_γ pr_γ⁻¹ D₊(x_{I γ})`, and for every `K` the pullback of `y_K / y_I` to
`U_I` is the product over `γ` of the pullbacks along `pr_γ` of `x_{K γ} / x_{I γ}`. -/
@[mmp "lem_tzn1_lg_equivariant_embedding_segre"]
public theorem exists_segre_morphism (k : Type u) [Field k] (S : Type) [Fintype S]
    (ι : Type u) :
    ∃ (s : widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι)
        (fun _ => ProjSpace.toSpec k ι) ⟶ ProjSpace k (S → ι))
      (hs : ∀ I : S → ι,
        s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
          ⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ))),
      ∀ I K : S → ι,
        s.appLE _ _ (hs I).ge
            ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (S → ι) k)
              (MvPolynomial.X I)).hom
              (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (S → ι) k)
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                  (MvPolynomial.isHomogeneous_X k I)) 1 (MvPolynomial.X K)
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                  (MvPolynomial.isHomogeneous_X k K)))) =
          ∏ γ, (WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ).appLE _ _
            (iInf_le (fun γ' => WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ' ⁻¹ᵁ
              Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ'))) γ)
            ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule ι k)
              (MvPolynomial.X (I γ))).hom
              (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule ι k)
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                  (MvPolynomial.isHomogeneous_X k (I γ))) 1 (MvPolynomial.X (K γ))
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                  (MvPolynomial.isHomogeneous_X k (K γ))))) := by
  obtain ⟨s, hsU, hsA⟩ := exists_glue_proj (MvPolynomial.homogeneousSubmodule (S → ι) k)
    (fun I : S → ι => segreU k S ι I) (segreU_iSup k S ι) (fun I => segreRing k S ι I)
    (fun I => segreRing_irrelevant k S ι I) (fun I I' => segreUnit k S ι I I')
    (fun I I' {d a} ha => segreRing_scale k S ι I I' ha)
  have hs : ∀ I : S → ι,
      s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
        segreU k S ι I := by
    intro I
    apply le_antisymm
    · calc s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I)
          = s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
              (MvPolynomial.X I) ⊓ ⨆ I', segreU k S ι I' := by rw [segreU_iSup, inf_top_eq]
        _ = ⨆ I', (s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
              (MvPolynomial.X I) ⊓ segreU k S ι I') := inf_iSup_eq _ _
        _ ≤ segreU k S ι I := iSup_le fun I' => by
            rw [hsU I' one_pos (segreX_mem k (S → ι) I)]
            exact segreBasicOpen_le k S ι I I'
    · have h := hsU I one_pos (segreX_mem k (S → ι) I)
      rw [segreRing_X_self, Scheme.basicOpen_one] at h
      exact inf_eq_right.mp h
  refine ⟨s, hs, fun I K => ?_⟩
  have h := hsA I one_pos (segreX_mem k (S → ι) I) (hs I).ge 1 (MvPolynomial.X K)
    (segreX_mem k (S → ι) K)
  rw [segreRing_X_self, one_pow, mul_one, segreRing_X] at h
  exact h

end MMP.Mori
