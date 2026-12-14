module
public import Mathlib
public import MMP.Attr

/-!
# Smooth morphisms are étale-locally affine spaces

Let `h : Y' ⟶ Y` be a morphism of schemes which is smooth at a point `y'`, and let `V` be an
affine open neighbourhood of `h y'`. Then there are an integer `d`, an affine open neighbourhood
`U` of `y'` with `h(U) ⊆ V`, and an étale morphism `U ⟶ 𝔸^d_V` over `V`.

The proof is local algebra: on an affine open `U₀ ⊆ h⁻¹ V` around `y'` the ring map
`Γ(Y, V) → Γ(Y', U₀)` is of finite presentation and smooth at the prime of `y'`, so it is
standard smooth after inverting some `r ∉ 𝔭_{y'}`, and a standard smooth algebra of relative
dimension `d` is étale over the polynomial ring in `d` variables.

## Main results

* `exists_etale_affineSpace_of_smooth`: a morphism smooth at `y'` is, on an affine open
  neighbourhood of `y'`, étale over affine `d`-space over `V`.

## Implementation notes

"Smooth at `y'`" is recorded as an open neighbourhood `W` of `y'` with `W.ι ≫ h` smooth, which is
the definition in [stacks-project] and does not require `h` to be locally of finite presentation
away from `y'`. For `h` smooth take `W = ⊤`; for `h` locally of finite presentation with
`y' ∈ h.smoothLocus` take `W = h.smoothLocus` (by `Scheme.Hom.preimage_smoothLocus_eq` and
`Scheme.Hom.smoothLocus_eq_top_iff`).

Affine `d`-space over `V` is `𝔸(ULift (Fin d); V)`, the `ULift` placing the index type in the
universe of the schemes. "Over `V`" is the equation `g ≫ (𝔸(_; V) ↘ V) = h.resLE V U _`, the
restriction `U ⟶ V` of `h`; the conclusion `U ≤ W` is recorded as well.

## References

* [The Stacks Project, Tag 054L][stacks-project]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **Smooth morphisms are étale-locally affine spaces** (Stacks 054L). Let `h : Y' ⟶ Y` be
smooth on an open neighbourhood `W` of `y'`, and let `V` be an affine open neighbourhood of
`h y'`. Then there are `d : ℕ`, an affine open `U ∋ y'` with `U ⊆ W ∩ h⁻¹ V`, and an étale
morphism `g : U ⟶ 𝔸^d_V` over `V`. -/
@[mmp "lem_tsr_lib_smooth_etale_local_structure"]
public theorem exists_etale_affineSpace_of_smooth {Y' Y : Scheme.{u}} (h : Y' ⟶ Y)
    {W : Y'.Opens} [Smooth (W.ι ≫ h)] {y' : Y'} (hyW : y' ∈ W) {V : Y.Opens}
    (hV : IsAffineOpen V) (hyV : h y' ∈ V) :
    ∃ (d : ℕ) (U : Y'.Opens) (_ : IsAffineOpen U) (_ : y' ∈ U) (_ : U ≤ W)
      (hUV : U ≤ h ⁻¹ᵁ V) (g : U.toScheme ⟶ 𝔸(ULift.{u} (Fin d); V)),
      Etale g ∧ g ≫ 𝔸(ULift.{u} (Fin d); V) ↘ V = h.resLE V U hUV := by
  have ring : ∀ {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [Smooth f] (x : X),
      ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (d : ℕ)
        (g : MvPolynomial (ULift.{u} (Fin d)) Γ(S, ⊤) →+* Γ(X, U)),
        g.Etale ∧ g.comp MvPolynomial.C = (f.appLE ⊤ U le_top).hom := by
    intro X S _ f _ x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hUV : U ≤ f ⁻¹ᵁ ⊤ := le_top
    have := f.finitePresentation_appLE (isAffineOpen_top S) hU hUV
    algebraize [(f.appLE ⊤ U hUV).hom]
    have H : (f.stalkMap x).hom.FormallySmooth := by
      rw [← Scheme.Hom.mem_smoothLocus, f.smoothLocus_eq_top]; trivial
    have : Algebra.IsSmoothAt _ _ :=
      (formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top S) U hU hUV hxU).mp H
    obtain ⟨r, hrx, hr⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth Γ(S, ⊤)
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    have hxr : x ∈ X.basicOpen r := by
      rwa [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
        ← hU.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
        IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec] at hrx
    have := hU.isLocalization_basicOpen r
    have hle : X.basicOpen r ≤ f ⁻¹ᵁ ⊤ := le_top
    have hstd : (f.appLE ⊤ (X.basicOpen r) hle).hom.IsStandardSmooth := by
      rw [← RingHom.isStandardSmooth_algebraMap] at hr
      convert
        RingHom.isStandardSmooth_respectsIso.1 _
          (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr
      ext
      dsimp
      simp only [IsScalarTower.algebraMap_apply Γ(S, ⊤) Γ(X, U) (Localization _),
        IsLocalization.map_eq]
      simp only [RingHom.algebraMap_toAlgebra, RingHomCompTriple.comp_apply,
        ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
    obtain ⟨d, g, hgC, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hstd
    refine ⟨_, hU.basicOpen r, hxr, d,
      g.comp (MvPolynomial.renameEquiv Γ(S, ⊤) Equiv.ulift).toRingEquiv.toRingHom,
      RingHom.Etale.respectsIso.2 g _ hg, ?_⟩
    rw [← hgC]
    ext r
    simp
  have sch : ∀ {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [Smooth f] (x : X),
      ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (d : ℕ)
        (G : U.toScheme ⟶ 𝔸(ULift.{u} (Fin d); S)),
        Etale G ∧ G ≫ 𝔸(ULift.{u} (Fin d); S) ↘ S = U.ι ≫ f := by
    intro X S _ f _ x
    obtain ⟨U, hU, hxU, d, g, hg, hgC⟩ := ring f x
    refine ⟨U, hU, hxU, d,
      hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫ (AffineSpace.isoOfIsAffine _ S).inv,
      ?_, ?_⟩
    · have : Etale (Spec.map (CommRingCat.ofHom g)) := by
        rw [HasRingHomProperty.Spec_iff (P := @Etale)]; exact hg
      infer_instance
    · have key := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top S) hU le_top
      rw [IsAffineOpen.fromSpec_top] at key
      rw [Category.assoc, Category.assoc, AffineSpace.isoOfIsAffine_inv_over,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hgC, CommRingCat.ofHom_hom, key,
        IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]
  have : IsAffine V := hV
  obtain ⟨U₀, hU₀, hxU₀, d, G, hG, hGo⟩ := sch ((W.ι ≫ h) ∣_ V) ⟨⟨y', hyW⟩, hyV⟩
  let ι : ((W.ι ≫ h) ⁻¹ᵁ V).toScheme ⟶ Y' := ((W.ι ≫ h) ⁻¹ᵁ V).ι ≫ W.ι
  refine ⟨d, ι ''ᵁ U₀, hU₀.image_of_isOpenImmersion ι, ⟨_, hxU₀, rfl⟩, ?_, ?_,
    (ι.isoImage U₀).inv ≫ G, inferInstance, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.1.2
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc,
      reassoc_of% hGo, morphismRestrict_ι, Iso.inv_comp_eq, Scheme.Hom.isoImage_hom_ι_assoc]
    simp [ι]

end MMP
