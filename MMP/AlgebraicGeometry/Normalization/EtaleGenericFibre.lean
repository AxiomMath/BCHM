module

public import Mathlib
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalk.PullbackMono

/-!
# The generic fibre of an étale morphism and normalizations over affine schemes

Let `A ⟶ R` be an étale extension of domains with fraction fields `K` and `K'`. Then
`K ⊗_A R` is a localization of `R` and is étale over the field `K`, hence a field between `R`
and `K'`; so `K ⊗_A R ≅ K'`. Geometrically: if `h : V₁ ⟶ B` is an étale dominant morphism of
integral schemes from an affine scheme into an affine open `U` of `B`, the generic fibre of `h`
is `Spec K(V₁)`, and for any field extension `L` of `K(B)` the pullback of
`Spec L ⟶ Spec K(B) ⟶ B` along `h` is `Spec (K(V₁) ⊗_{K(B)} L)`.

The file also records two facts about the normalization `f.normalization` of a quasi-compact
quasi-separated morphism `f`: it is unchanged, over the target, by precomposing `f` with an
isomorphism, and over an affine target `Y` it is `Spec` of the integral closure of `Γ(Y, ⊤)`
in `Γ(X, ⊤)`.

## Main definitions

* `MMP.Scheme.fromSpecExtension B L`: the morphism `Spec L ⟶ Spec K(B) ⟶ B` for a field
  extension `L` of the function field of an integral scheme `B`.

## Main results

* `Algebra.Etale.bijective_lift_of_isFractionRing`: `K ⊗_A R ≅ K'` for an étale extension of
  domains `A ⟶ R` with fraction fields `K` and `K'`.
* `CommRingCat.isPushout_tensorProduct_of_etale_of_isFractionRing`: the corresponding pushout
  square of rings, base changed to a `K`-algebra `L`.
* `MMP.Scheme.isPullback_spec_tensorProduct_functionField`: the pullback of
  `MMP.Scheme.fromSpecExtension B L` along an étale dominant `h : V₁ ⟶ B` with affine source
  landing in an affine open is `Spec (K(V₁) ⊗_{K(B)} L)`.
* `AlgebraicGeometry.Scheme.Hom.exists_normalization_iso_of_iso_comp`: the normalizations of
  `f` and of `e.hom ≫ f` agree over the target.
* `AlgebraicGeometry.Scheme.Hom.exists_normalization_iso_spec_integralClosure`: over an affine
  target, the normalization is `Spec` of an integral closure.
* `AlgebraicGeometry.Scheme.SpecMap_comp_isoSpec_inv_appTop`: `Spec T ⟶ Spec Γ(Y, ⊤) ≅ Y`
  induces the given ring map on global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

section Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- For an étale extension of domains `A ⟶ R` with fraction fields `K` and `K'`, the natural map
`K ⊗_A R ⟶ K'` is bijective. -/
theorem Algebra.Etale.bijective_lift_of_isFractionRing
    {A R K K' : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    [Algebra.Etale A R] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra R K'] [IsFractionRing R K'] [Algebra K K'] [Algebra A K']
    [IsScalarTower A K K'] [IsScalarTower A R K'] :
    Function.Bijective
      (Algebra.TensorProduct.lift (Algebra.ofId K K') (IsScalarTower.toAlgHom A R K')
        (fun _ _ => Commute.all _ _) : K ⊗[A] R →ₐ[K] K') := by
  have hinj : Function.Injective (algebraMap A R) := by
    refine Function.Injective.of_comp (f := algebraMap R K') ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective A K)
  have hle : Algebra.algebraMapSubmonoid R (nonZeroDivisors A) ≤ nonZeroDivisors R :=
    map_le_nonZeroDivisors_of_injective _ hinj le_rfl
  haveI : IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors A)) (K ⊗[A] R) :=
    IsLocalization.tensorRight (R := A) (S := R) (A := K) (nonZeroDivisors A)
  haveI : IsDomain (K ⊗[A] R) := IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[A] R) hle
  haveI := Algebra.FormallyUnramified.finite_of_free K (K ⊗[A] R)
  have hfield : IsField (K ⊗[A] R) := isField_of_isIntegral_of_isField' (Field.toIsField K)
  set f : K ⊗[A] R →ₐ[K] K' :=
    Algebra.TensorProduct.lift (Algebra.ofId K K') (IsScalarTower.toAlgHom A R K')
      (fun _ _ => Commute.all _ _)
  have hfr (r : R) : f (algebraMap R (K ⊗[A] R) r) = algebraMap R K' r := by
    change f ((1 : K) ⊗ₜ[A] r) = _
    simp [f, Algebra.TensorProduct.lift_tmul]
  letI := hfield.toField
  refine ⟨f.toRingHom.injective, fun z => ?_⟩
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  refine ⟨algebraMap R (K ⊗[A] R) r / algebraMap R (K ⊗[A] R) s, ?_⟩
  rw [map_div₀, hfr, hfr]

end Algebra

/-- For an étale extension of domains `A ⟶ R` with fraction fields `K` and `K'` and a
`K`-algebra `L`, the square `A ⟶ K ⟶ L`, `A ⟶ R ⟶ K' ⟶ K' ⊗_K L` is a pushout of rings. -/
theorem CommRingCat.isPushout_tensorProduct_of_etale_of_isFractionRing
    {A R K K' L : Type u} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    [Algebra.Etale A R] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra R K'] [IsFractionRing R K'] [Algebra K K'] [Algebra A K']
    [IsScalarTower A K K'] [IsScalarTower A R K'] [CommRing L] [Algebra K L] :
    IsPushout (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap A K)))
      (CommRingCat.ofHom (algebraMap A R))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : L →+* K' ⊗[K] L))
      (CommRingCat.ofHom ((Algebra.TensorProduct.includeLeftRingHom : K' →+* K' ⊗[K] L).comp
        (algebraMap R K'))) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := K) (B := R)
  have H1 : IsPushout (CommRingCat.ofHom (algebraMap A K)) (CommRingCat.ofHom (algebraMap A R))
      (CommRingCat.ofHom (algebraMap K K')) (CommRingCat.ofHom (algebraMap R K')) := by
    refine (CommRingCat.isPushout_tensorProduct A K R).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (RingEquiv.ofBijective _
        (Algebra.Etale.bijective_lift_of_isFractionRing (K := K) (K' := K'))).toCommRingCatIso
      (by simp) (by simp) ?_ ?_ <;> ext <;> simp
  simpa using H1.paste_horiz (CommRingCat.isPushout_tensorProduct K K' L).flip

namespace MMP.Scheme

/-- For a field extension `L` of the function field of an integral scheme `B`, the morphism
`Spec L ⟶ Spec K(B) ⟶ B`. -/
noncomputable abbrev fromSpecExtension (B : AlgebraicGeometry.Scheme.{u}) [IsIntegral B]
    (L : Type u) [Field L] [Algebra B.functionField L] : Spec (.of L) ⟶ B :=
  Spec.map (CommRingCat.ofHom (algebraMap B.functionField L)) ≫ B.fromSpecStalk (genericPoint B)

/-- Let `h : V₁ ⟶ B` be an étale dominant morphism of integral schemes from an affine scheme,
with image in an affine open `U` of `B`, and let `L` be a field extension of `K(B)`. Then the
pullback of `Spec L ⟶ B` along `h` is `Spec (K(V₁) ⊗_{K(B)} L)`, with the projection to `V₁`
induced by the germ `Γ(V₁, ⊤) ⟶ K(V₁)` at the generic point. -/
theorem isPullback_spec_tensorProduct_functionField
    {B V₁ : AlgebraicGeometry.Scheme.{u}} [IsIntegral B] [IsIntegral V₁] [IsAffine V₁]
    (L : Type u) [Field L] [Algebra B.functionField L] (U : B.Opens) (hU : IsAffineOpen U)
    (h : V₁ ⟶ B) [Etale h] [IsDominant h] (hhU : Set.range h.base ⊆ U) :
    letI := MMP.Mori.functionFieldMapAlgebra h
    IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        L →+* V₁.functionField ⊗[B.functionField] L)))
      (Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.includeLeftRingHom :
          V₁.functionField →+* V₁.functionField ⊗[B.functionField] L).comp
          (V₁.presheaf.Γgerm (genericPoint V₁)).hom)) ≫ V₁.isoSpec.inv)
      (fromSpecExtension B L) h := by
  letI := MMP.Mori.functionFieldMapAlgebra h
  obtain ⟨x⟩ := (inferInstance : Nonempty V₁)
  have hηU : genericPoint B ∈ U :=
    (genericPoint_specializes (h.base x)).mem_open U.2 (hhU ⟨x, rfl⟩)
  haveI : Nonempty U := ⟨⟨genericPoint B, hηU⟩⟩
  have hle : (⊤ : V₁.Opens) ≤ h ⁻¹ᵁ U := fun y _ => hhU ⟨y, rfl⟩
  let germ : Γ(B, U) ⟶ B.functionField := B.presheaf.germ U (genericPoint B) hηU
  let φ : Γ(B, U) ⟶ Γ(V₁, ⊤) := h.appLE U ⊤ hle
  let γ : Γ(V₁, ⊤) ⟶ V₁.functionField := V₁.presheaf.Γgerm (genericPoint V₁)
  have e2 : B.fromSpecStalk (genericPoint B) = Spec.map germ ≫ hU.fromSpec := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hηU]
    rfl
  have e3 : V₁.fromSpecStalk (genericPoint V₁) = Spec.map γ ≫ V₁.isoSpec.inv := by
    rw [← (isAffineOpen_top V₁).fromSpecStalk_eq_fromSpecStalk (x := genericPoint V₁) trivial]
    change Spec.map (V₁.presheaf.germ ⊤ _ _) ≫ (isAffineOpen_top V₁).fromSpec = _
    rw [IsAffineOpen.fromSpec_top]
    rfl
  have e4 : Spec.map φ ≫ hU.fromSpec = V₁.isoSpec.inv ≫ h := by
    simpa only [IsAffineOpen.fromSpec_top] using
      IsAffineOpen.SpecMap_appLE_fromSpec h hU (isAffineOpen_top V₁) hle
  have key : Spec.map (CommRingCat.ofHom (functionFieldMap h)) ≫ Spec.map germ =
      Spec.map γ ≫ Spec.map φ := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, ← e2,
      functionFieldMap_fromSpecStalk h, e3, Category.assoc, ← e4]
  rw [← Spec.map_comp, ← Spec.map_comp] at key
  have hcomm (a : Γ(B, U)) : functionFieldMap h (germ.hom a) = γ.hom (φ.hom a) := by
    simpa using congrArg (fun f => f.hom a) (Spec.map_injective key)
  letI : Algebra Γ(B, U) B.functionField := germ.hom.toAlgebra
  letI : Algebra Γ(B, U) Γ(V₁, ⊤) := φ.hom.toAlgebra
  letI : Algebra Γ(V₁, ⊤) V₁.functionField := γ.hom.toAlgebra
  letI : Algebra Γ(B, U) V₁.functionField := (γ.hom.comp φ.hom).toAlgebra
  haveI : IsScalarTower Γ(B, U) B.functionField V₁.functionField :=
    IsScalarTower.of_algebraMap_eq (fun a => (hcomm a).symm)
  haveI : IsScalarTower Γ(B, U) Γ(V₁, ⊤) V₁.functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing Γ(B, U) B.functionField :=
    functionField_isFractionRing_of_isAffineOpen B U hU
  haveI : Nonempty (⊤ : V₁.Opens) := ⟨⟨x, trivial⟩⟩
  haveI : IsFractionRing Γ(V₁, ⊤) V₁.functionField :=
    functionField_isFractionRing_of_isAffineOpen V₁ ⊤ (isAffineOpen_top V₁)
  haveI : Algebra.Etale Γ(B, U) Γ(V₁, ⊤) :=
    HasRingHomProperty.appLE @Etale h inferInstance ⟨U, hU⟩ ⟨⊤, isAffineOpen_top V₁⟩ hle
  have H := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct_of_etale_of_isFractionRing (A := Γ(B, U))
      (R := Γ(V₁, ⊤)) (K := B.functionField) (K' := V₁.functionField) (L := L))).comp_mono
    hU.fromSpec
  refine IsPullback.of_iso H (Iso.refl _) (Iso.refl _) V₁.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  · simp [e2, fromSpecExtension]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact e4

end MMP.Scheme

namespace AlgebraicGeometry.Scheme

/-- For an affine scheme `Y` and a ring map `c : Γ(Y, ⊤) ⟶ T`, the morphism
`Spec T ⟶ Spec Γ(Y, ⊤) ≅ Y` induces `c` on global sections. -/
theorem SpecMap_comp_isoSpec_inv_appTop {Y : Scheme.{u}} [IsAffine Y] {T : CommRingCat.{u}}
    (c : Γ(Y, ⊤) ⟶ T) :
    (Spec.map c ≫ Y.isoSpec.inv).appTop ≫ (Scheme.ΓSpecIso T).hom = c := by
  have h0 : Y.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(Y, ⊤)).hom = 𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop,
      Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc, h0,
    Category.id_comp]

namespace Hom

/-- Precomposing a quasi-compact quasi-separated morphism `f : X ⟶ Y` with an isomorphism
`X' ≅ X` does not change its normalization over `Y`. -/
theorem exists_normalization_iso_of_iso_comp {X' X Y : Scheme.{u}} (f : X ⟶ Y) (e : X' ≅ X)
    (f' : X' ⟶ Y) (hf' : e.hom ≫ f = f') [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact f'] [QuasiSeparated f'] :
    ∃ ψ : f'.normalization ≅ f.normalization,
      ψ.hom ≫ f.fromNormalization = f'.fromNormalization := by
  subst hf'
  refine ⟨⟨(e.hom ≫ f).normalizationDesc (e.hom ≫ f.toNormalization) f.fromNormalization
      (by simp), f.normalizationDesc (e.inv ≫ (e.hom ≫ f).toNormalization)
      (e.hom ≫ f).fromNormalization (by simp), ?_, ?_⟩, by simp⟩
  · exact normalization.hom_ext (e.hom ≫ f) _ _ (e.hom ≫ f).fromNormalization
      (by simp) (by simp) (by simp)
  · exact normalization.hom_ext f _ _ f.fromNormalization (by simp) (by simp) (by simp)

/-- Over an affine scheme `Y`, the normalization of a quasi-compact quasi-separated morphism
`f : X ⟶ Y` is, over `Y`, the spectrum of the integral closure of `Γ(Y, ⊤)` in `Γ(X, ⊤)`. -/
theorem exists_normalization_iso_spec_integralClosure {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    ∃ ψ : f.normalization ≅ Spec (.of (integralClosure Γ(Y, ⊤) Γ(X, ⊤))),
      ψ.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, ⊤)))) ≫ Y.isoSpec.inv =
        f.fromNormalization := by
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  haveI : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  let e : Γ(f.normalization, ⊤) ≅ .of (integralClosure Γ(Y, ⊤) Γ(X, ⊤)) :=
    f.normalizationObjIso (isAffineOpen_top Y)
  refine ⟨f.normalization.isoSpec ≪≫ Scheme.Spec.mapIso e.symm.op, ?_⟩
  have h1 : f.fromNormalization.appTop =
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, ⊤))) ≫ e.inv :=
    f.fromNormalization_app (isAffineOpen_top Y)
  have h2 := Scheme.toSpecΓ_naturality f.fromNormalization
  rw [← Scheme.isoSpec_hom, ← Scheme.isoSpec_hom, h1, Spec.map_comp] at h2
  rw [Iso.trans_hom, Category.assoc, ← cancel_mono Y.isoSpec.hom, h2]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Hom

end AlgebraicGeometry.Scheme
