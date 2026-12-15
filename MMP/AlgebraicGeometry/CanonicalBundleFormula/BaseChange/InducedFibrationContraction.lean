module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.Geometrically.GenericFibreIntegral
public import MMP.AlgebraicGeometry.FiberSpace.GenericFibreGlobalFunctions
public import MMP.AlgebraicGeometry.Geometrically.GenericFibreNormal
public import MMP.AlgebraicGeometry.Normalization.IntegralScheme

/-!
# Induced fibrations of contractions are contractions

Let `f : X ⟶ Y` be a contraction of normal varieties over a field `k` of characteristic zero and
`α : Y' ⟶ Y` a dominant morphism from a normal `k`-variety `Y'`. If `f' : (X', B') → Y'`, with
`ν_X : X' ⟶ X`, is the fibration induced by `α` (`Flips.IsInducedFibration`), then `f'` is a
contraction: it is proper, and `𝒪_{Y'} → f'_* 𝒪_{X'}` is an isomorphism.

Let `Z` be the closure, with its reduced structure, of the image of `X ×_Y Spec k(Y') → X ×_Y Y'`.
The projection `X ×_Y Y' → Y'` is the base change of the proper `f`, its restriction to `Z` is
proper and the normalization `X' → Z` is finite, so `f'` is proper; it is dominant, hence
surjective. The generic fibre of `f'` is the normalization of `X_η ×_{k(Y)} Spec k(Y')`, which is
already normal, with ring of global functions `k(Y')`; so the Stein factorization of `f'` is finite
and birational onto the normal `Y'`, hence an isomorphism.

## Main results

* `Flips.IsInducedFibration.isContraction`: the induced fibration `f' : X' ⟶ Y'` is a contraction.

## Implementation notes

The structure morphism of `X'` is taken to be `f' ≫ s_{Y'}`, so `α` need not commute with the
structure morphisms; when `α ≫ s_Y = s_{Y'}` it agrees with `ν_X ≫ s_X`, since
`ν_X ≫ f = f' ≫ α`. Ambro works over `ℂ`, with `α` proper and generically finite; here `k` is
any field of characteristic zero, and neither the properness nor the generic finiteness of `α` is
used: the properness of `f'` comes from that of `f`.

The generic fibre of `f'` is compared with `X_η ×_{k(Y)} Spec k(Y')` through the universal
property of the normalization: a morphism from a normal scheme to `Z` sending generic points to
the generic point lifts uniquely to `X'`. The generic fibre `T` of `f'` is normal, and the
canonical morphism `T ⟶ X_η ×_{k(Y)} Spec k(Y')` has a section, obtained by lifting the
(normal) target; uniqueness of lifts shows that the two are inverse isomorphisms, so the ring of
global functions of `T` is `k(Y')` and the Stein factorization of `f'` is trivial.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- Relative normalization only depends on the source up to isomorphism. -/
private theorem exists_iso_normalization_aux {X X' Y : Scheme.{u}} (e : X ≅ X') (k : X' ⟶ Y)
    (k' : X ⟶ Y) (hk : k' = e.hom ≫ k) [QuasiCompact k] [QuasiSeparated k]
    [QuasiCompact k'] [QuasiSeparated k'] :
    ∃ ε : k'.normalization ≅ k.normalization,
      ε.hom ≫ k.fromNormalization = k'.fromNormalization := by
  have hk2 : k = e.inv ≫ k' := by rw [hk]; simp
  let a : k'.normalization ⟶ k.normalization :=
    k'.normalizationDesc (e.hom ≫ k.toNormalization) k.fromNormalization (by rw [hk]; simp)
  let b : k.normalization ⟶ k'.normalization :=
    k.normalizationDesc (e.inv ≫ k'.toNormalization) k'.fromNormalization (by rw [hk2]; simp)
  have ha : a ≫ k.fromNormalization = k'.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hb : b ≫ k'.fromNormalization = k.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hta : k'.toNormalization ≫ a = e.hom ≫ k.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have htb : k.toNormalization ≫ b = e.inv ≫ k'.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine Scheme.Hom.normalization.hom_ext k' _ _ k'.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, hta, Category.assoc, htb]; simp
    · rw [Category.assoc, hb, ha]
    · simp
  · refine Scheme.Hom.normalization.hom_ext k _ _ k.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htb, Category.assoc, hta]; simp
    · rw [Category.assoc, ha, hb]
    · simp

/-- The residue map at the generic point of an integral scheme is an isomorphism. -/
private theorem isIso_residue_genericPoint (Z : Scheme.{u}) [IsIntegral Z] :
    IsIso (Z.residue (genericPoint Z)) := by
  have hbij : Function.Bijective (Z.residue (genericPoint Z)).hom := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk (genericPoint Z)) :=
      (IsLocalRing.residue_eq_zero_iff a).mp ha
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField _)] at this
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

/-- Universal property of the normalization of an integral scheme `Z`, the relative normalization
of `Spec K(Z) ⟶ Z`: a morphism from a normal scheme sending generic points to the generic point
lifts uniquely. -/
private theorem existsUnique_lift_integralNormalization (Z : Scheme.{u}) [IsIntegral Z]
    {T : Scheme.{u}} [IsNormal T] (u : T ⟶ Z) (hu : ∀ t ∈ genericPoints T, u t = genericPoint Z) :
    ∃! s : T ⟶ (Z.fromSpecStalk (genericPoint Z)).normalization,
      s ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization = u := by
  have hZ := MMP.finite_irreducibleComponents_of_isIntegral Z
  have : IsIso (Z.residue (genericPoint Z)) := isIso_residue_genericPoint Z
  let b : Spec (Z.residueField (genericPoint Z)) ≅ Spec (Z.presheaf.stalk (genericPoint Z)) :=
    asIso (Spec.map (Z.residue (genericPoint Z)))
  let c : Spec (Z.residueField (genericPoint Z)) ≅ Z.genericPointResidueSpectrum :=
    asIso (MMP.specFunctionFieldToGenericPointResidueSpectrum Z)
  let e0 : Spec (Z.presheaf.stalk (genericPoint Z)) ≅ Z.genericPointResidueSpectrum :=
    b.symm ≪≫ c
  have he0 : Z.fromSpecStalk (genericPoint Z) = e0.hom ≫ Z.fromGenericPointResidueFields := by
    simp only [e0, Iso.trans_hom, Iso.symm_hom, Category.assoc, c, asIso_hom,
      MMP.specFunctionFieldToGenericPointResidueSpectrum_comp]
    rw [Iso.eq_inv_comp]
    rfl
  have hc : Z.fromGenericPointResidueFields = e0.inv ≫ Z.fromSpecStalk (genericPoint Z) := by
    rw [he0]
    simp
  have : QuasiCompact Z.fromGenericPointResidueFields := by
    rw [hc]
    infer_instance
  have : QuasiSeparated Z.fromGenericPointResidueFields := by
    rw [hc]
    infer_instance
  obtain ⟨ε, hε⟩ := exists_iso_normalization_aux e0 Z.fromGenericPointResidueFields
    (Z.fromSpecStalk (genericPoint Z)) he0
  obtain ⟨g, hg, huniq⟩ := Scheme.existsUnique_lift_normalization hZ u
    (fun η => by
      rw [hu η.1 η.2]
      rw [genericPoints_eq_singleton]; rfl)
  refine ⟨g ≫ ε.inv, ?_, ?_⟩
  · have : ε.inv ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization =
        Z.fromGenericPointResidueFields.fromNormalization := by
      rw [Iso.inv_comp_eq, hε]
    simp only [Category.assoc, this]
    exact hg
  · intro y hy
    have : y ≫ ε.hom = g := by
      refine huniq _ ?_
      show (y ≫ ε.hom) ≫ Scheme.Hom.fromNormalization Z.fromGenericPointResidueFields = u
      rw [Category.assoc, hε]; exact hy
    rw [← this]; simp

/-- Transport of the universal property of the normalization along an isomorphism. -/
private theorem existsUnique_lift_of_iso_integralNormalization (Z : Scheme.{u}) [IsIntegral Z]
    {X' : Scheme.{u}} (e : X' ≅ (Z.fromSpecStalk (genericPoint Z)).normalization)
    {T : Scheme.{u}} [IsNormal T] (u : T ⟶ Z) (hu : ∀ t ∈ genericPoints T, u t = genericPoint Z) :
    ∃! s : T ⟶ X', s ≫ e.hom ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization = u := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_lift_integralNormalization Z u hu
  refine ⟨s ≫ e.inv, ?_, fun y hy => ?_⟩
  · show (s ≫ e.inv) ≫ e.hom ≫ (Z.fromSpecStalk (genericPoint Z)).fromNormalization = u
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact hs
  · have : y ≫ e.hom = s := huniq _ (by simpa only [Category.assoc] using hy)
    rw [← this]
    simp

/-- The pullback of `f` along `ρ ≫ fromSpecResidueField y` is the base change of the fibre of `f`
over `y` along `ρ`. -/
lemma exists_isPullback_pullback_comp_fromSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) {K : Type u} [Field K] (ρ : Spec (.of K) ⟶ Spec (Y.residueField y)) :
    ∃ l, IsPullback l (pullback.snd f (ρ ≫ Y.fromSpecResidueField y))
      (f.fiberToSpecResidueField y) ρ := by
  have w : pullback.fst f (ρ ≫ Y.fromSpecResidueField y) ≫ f =
      (pullback.snd f (ρ ≫ Y.fromSpecResidueField y) ≫ ρ) ≫ Y.fromSpecResidueField y := by
    simp [pullback.condition]
  let l : pullback f (ρ ≫ Y.fromSpecResidueField y) ⟶ pullback f (Y.fromSpecResidueField y) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ρ) w
  refine ⟨l, ?_⟩
  refine IsPullback.of_right (h₁₂ := pullback.fst f (Y.fromSpecResidueField y)) (v₁₃ := f)
    (h₂₂ := Y.fromSpecResidueField y) ?_
    (by simp [l, Scheme.Hom.fiberToSpecResidueField]) (IsPullback.of_hasPullback _ _)
  simpa [l] using IsPullback.of_hasPullback f (ρ ≫ Y.fromSpecResidueField y)

private lemma isIntegral_pullback_of_geometricallyIntegral_aux {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (hG : GeometricallyIntegral (f.fiberToSpecResidueField y)) {K : Type u} [Field K]
    (ρ : Spec (.of K) ⟶ Spec (Y.residueField y)) :
    IsIntegral (pullback f (ρ ≫ Y.fromSpecResidueField y)) := by
  obtain ⟨l, h⟩ := exists_isPullback_pullback_comp_fromSpecResidueField f y ρ
  exact hG.geometrically_isIntegral ρ l (pullback.snd _ _) h

private lemma exists_factor_residueField_aux {Y : Scheme.{u}} {K : Type u} [Field K]
    (h : Spec (.of K) ⟶ Y) (y : Y) (hy : h (IsLocalRing.closedPoint K) = y) :
    ∃ ρ : Spec (.of K) ⟶ Spec (Y.residueField y), h = ρ ≫ Y.fromSpecResidueField y := by
  subst hy
  exact ⟨_, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y h).symm⟩

/-- The base change of a contraction, with normal source, to a field mapping to the generic point
of the target is integral, normal, and has the base field as ring of global functions. -/
private theorem isIntegral_isNormal_isIso_appTop_pullback_snd {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    (hf : IsContraction k sY sX f) [IsNormal X] [IsIntegral Y] {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ Y) (hξ : ξ (IsLocalRing.closedPoint K) = genericPoint Y) :
    IsIntegral (pullback f ξ) ∧ IsNormal (pullback f ξ) ∧ IsIso (pullback.snd f ξ).appTop := by
  have hG := IsContraction.geometricallyIntegral_fiberToSpecResidueField_genericPoint hf
  obtain ⟨ρ, hρ⟩ := exists_factor_residueField_aux ξ _ hξ
  obtain ⟨φ, hφ⟩ : ∃ φ : Y.residueField (genericPoint Y) ⟶ CommRingCat.of K,
      Spec.map φ = ρ := ⟨Spec.preimage ρ, by simp⟩
  letI : Algebra (Y.residueField (genericPoint Y)) K := φ.hom.toAlgebra
  have hρ' : ρ = Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (genericPoint Y)) K)) :=
    hφ.symm
  subst hρ
  refine ⟨isIntegral_pullback_of_geometricallyIntegral_aux f _ hG ρ, ?_⟩
  -- the comparison with the base change of the generic fibre
  obtain ⟨l, h⟩ := exists_isPullback_pullback_comp_fromSpecResidueField f (genericPoint Y) ρ
  have hN : IsNormal (pullback (f.fiberToSpecResidueField (genericPoint Y)) ρ) := by
    rw [hρ']
    exact MMP.Scheme.Hom.isNormal_pullback_fiberToSpecResidueField_genericPoint sY f K
  have hΓ : IsIso (pullback.snd (f.fiberToSpecResidueField (genericPoint Y)) ρ).appTop := by
    rw [hρ']
    exact IsContraction.isIso_appTop_pullback_snd_fiberToSpecResidueField_genericPoint hf K
  let ψ := h.isoPullback
  have hψ : ψ.hom ≫ pullback.snd _ _ =
      pullback.snd f (ρ ≫ Y.fromSpecResidueField (genericPoint Y)) :=
    h.isoPullback_hom_snd
  refine ⟨@isNormal_of_iso _ _ ψ hN, ?_⟩
  rw [← hψ, Scheme.Hom.comp_appTop]
  have : IsIso ψ.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map ψ.hom.op))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hΓ this

/-- A morphism of integral schemes sending a point to the generic point sends the generic point to
the generic point. -/
lemma apply_genericPoint_eq_of_apply_eq {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (g : A ⟶ B) (x : A) (hx : g x = genericPoint B) : g (genericPoint A) = genericPoint B := by
  have h₁ : g (genericPoint A) ⤳ g x := (genericPoint_specializes x).map g.continuous
  rw [hx] at h₁
  exact (h₁.antisymm (genericPoint_specializes _)).eq

/-- If the closure of the image of `gs` is the support of the closed subscheme `I`, a morphism
`gr` with the same image as `gs` factors through `I` by a dominant morphism. -/
lemma exists_isDominant_lift_subschemeι {S V W : Scheme.{u}} [IsReduced W] (I : S.IdealSheafData)
    (gs : V ⟶ S) (gr : W ⟶ S)
    (hI : I = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range gs), isClosed_closure⟩)
    (hrange : Set.range gr = Set.range gs) :
    ∃ h : W ⟶ I.subscheme, h ≫ I.subschemeι = gr ∧ IsDominant h := by
  have hrI : Set.range I.subschemeι = closure (Set.range gs) := by
    rw [hI, Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    rfl
  have hker : Scheme.Hom.ker I.subschemeι ≤ Scheme.Hom.ker gr := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range gr]
    refine hI.le.trans (le_of_eq (congrArg Scheme.IdealSheafData.vanishingIdeal ?_))
    apply TopologicalSpace.Closeds.ext
    show closure _ = closure (Set.range gr)
    rw [hrange]
  obtain ⟨h, hh⟩ : ∃ h : W ⟶ I.subscheme, h ≫ I.subschemeι = gr :=
    ⟨IsClosedImmersion.lift I.subschemeι gr hker, IsClosedImmersion.lift_fac _ _ _⟩
  refine ⟨h, hh, ⟨?_⟩⟩
  rw [DenseRange, dense_iff_closure_eq]
  have hce := I.subschemeι.isClosedEmbedding
  have e₁ : Set.range gr = I.subschemeι '' Set.range h := by
    rw [← hh]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨h w, ⟨w, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, by simp⟩
  have e₂ := hce.closure_image_eq (Set.range h)
  rw [← e₁, hrange, ← hrI] at e₂
  have e₃ : I.subschemeι '' Set.univ = I.subschemeι '' closure (Set.range h) := by
    rw [Set.image_univ, ← e₂]
  exact (hce.injective.image_injective e₃).symm

/-- The fibre of `f` over the generic point of `Y'` maps dominantly to the reduced closure `I` of
the image of the generic fibre. -/
private theorem exists_isDominant_lift_pullback_residueField {X Y Y' : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral Y'] (α : Y' ⟶ Y) (I : (pullback f α).IdealSheafData)
    (hI : I = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range
      (pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
        (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp))), isClosed_closure⟩)
    (ξ : Spec (Y'.residueField (genericPoint Y')) ⟶ Y)
    (hξ : ξ = Y'.fromSpecResidueField (genericPoint Y') ≫ α) [IsReduced (pullback f ξ)] :
    ∃ h : pullback f ξ ⟶ I.subscheme, IsDominant h ∧
      h ≫ I.subschemeι ≫ pullback.fst f α = pullback.fst f ξ ∧
      h ≫ I.subschemeι ≫ pullback.snd f α =
        pullback.snd f ξ ≫ Y'.fromSpecResidueField (genericPoint Y') := by
  subst hξ
  let gs : pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α) ⟶ pullback f α :=
    pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
      (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp)
  let c : pullback f (Y'.fromSpecResidueField (genericPoint Y') ≫ α) ⟶
      pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α) :=
    pullback.map f (Y'.fromSpecResidueField (genericPoint Y') ≫ α) f
      (Y'.fromSpecStalk (genericPoint Y') ≫ α) (𝟙 X) (Spec.map (Y'.residue (genericPoint Y')))
      (𝟙 Y) (by simp) (by simp [Scheme.fromSpecResidueField])
  have : IsIso (Y'.residue (genericPoint Y')) := isIso_residue_genericPoint Y'
  have : IsIso (Spec.map (Y'.residue (genericPoint Y'))) := inferInstance
  have : IsIso c := inferInstance
  let gr : pullback f (Y'.fromSpecResidueField (genericPoint Y') ≫ α) ⟶ pullback f α := c ≫ gs
  have hgr_fst : gr ≫ pullback.fst f α = pullback.fst f _ := by simp [gr, c, gs]
  have hgr_snd : gr ≫ pullback.snd f α =
      pullback.snd f _ ≫ Y'.fromSpecResidueField (genericPoint Y') := by
    simp [gr, c, gs, Scheme.fromSpecResidueField]
  have hrange : Set.range gr = Set.range gs := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨c w, by simp [gr]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := (inferInstance : Surjective c).surj y
      exact ⟨w, by simp [gr]⟩
  obtain ⟨h, hh, hdom⟩ := exists_isDominant_lift_subschemeι I gs gr hI hrange
  refine ⟨h, hdom, ?_, ?_⟩
  · rw [← Category.assoc, hh, hgr_fst]
  · rw [← Category.assoc, hh, hgr_snd]

/-- The fibre of `f'` over the generic point of `Y'` is isomorphic to the fibre of `f` over the
corresponding point, provided `X'` has the universal property of the normalization of `I`. -/
private theorem exists_isIso_pullback_comparison {X Y Y' X' : Scheme.{u}} (f : X ⟶ Y)
    (α : Y' ⟶ Y) (I : (pullback f α).IdealSheafData) (ν' : X' ⟶ I.subscheme) (η' : Y')
    [IsIntegral X'] [IsIntegral I.subscheme] {f' : X' ⟶ Y'}
    (hf' : f' = ν' ≫ I.subschemeι ≫ pullback.snd f α) (ξ : Spec (Y'.residueField η') ⟶ Y)
    (hξ : ξ = Y'.fromSpecResidueField η' ≫ α)
    (hTn : IsNormal (pullback f' (Y'.fromSpecResidueField η')))
    (hFlat : Flat (Y'.fromSpecResidueField η'))
    (hUP : ∀ {T : Scheme.{u}} [IsNormal T] (u : T ⟶ I.subscheme),
      (∀ t ∈ genericPoints T, u t = genericPoint I.subscheme) →
      ∃! s : T ⟶ X', s ≫ ν' = u)
    (h : pullback f ξ ⟶ I.subscheme)
    (hh_fst : h ≫ I.subschemeι ≫ pullback.fst f α = pullback.fst f ξ)
    (hh_snd : h ≫ I.subschemeι ≫ pullback.snd f α =
      pullback.snd f ξ ≫ Y'.fromSpecResidueField η')
    (s : pullback f ξ ⟶ X') (hs : s ≫ ν' = h)
    (hσc : s ≫ f' = pullback.snd f ξ ≫ Y'.fromSpecResidueField η')
    (hx0 : ν' (genericPoint X') = genericPoint I.subscheme) :
    ∃ p : pullback f' (Y'.fromSpecResidueField η') ⟶ pullback f ξ,
      IsIso p ∧ p ≫ pullback.snd f ξ = pullback.snd f' (Y'.fromSpecResidueField η') := by
  have := hTn
  have := hFlat
  have hcondf : pullback.fst f' (Y'.fromSpecResidueField η') ≫ ν' ≫ I.subschemeι ≫
      pullback.snd f α = pullback.snd f' (Y'.fromSpecResidueField η') ≫
        Y'.fromSpecResidueField η' := by
    rw [← hf']
    exact pullback.condition
  let σ : pullback f ξ ⟶ pullback f' (Y'.fromSpecResidueField η') :=
    pullback.lift s (pullback.snd f ξ) hσc
  let νX : X' ⟶ X := ν' ≫ I.subschemeι ≫ pullback.fst f α
  have hcond : (pullback.fst f' (Y'.fromSpecResidueField η') ≫ νX) ≫ f =
      pullback.snd f' (Y'.fromSpecResidueField η') ≫ ξ := by
    rw [hξ, ← Category.assoc (pullback.snd f' _), ← hcondf]
    simp only [Category.assoc, νX]
    rw [pullback.condition (f := f) (g := α)]
  let p : pullback f' (Y'.fromSpecResidueField η') ⟶ pullback f ξ :=
    pullback.lift (pullback.fst f' (Y'.fromSpecResidueField η') ≫ νX)
      (pullback.snd f' (Y'.fromSpecResidueField η')) hcond
  have hp_fst : p ≫ pullback.fst f ξ =
      pullback.fst f' (Y'.fromSpecResidueField η') ≫ νX := pullback.lift_fst _ _ _
  have hp_snd : p ≫ pullback.snd f ξ = pullback.snd f' (Y'.fromSpecResidueField η') :=
    pullback.lift_snd _ _ _
  have hσp : σ ≫ p = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · have e : σ ≫ pullback.fst f' (Y'.fromSpecResidueField η') = s := pullback.lift_fst _ _ _
      rw [Category.assoc, hp_fst, ← Category.assoc, e]
      show (s ≫ ν') ≫ I.subschemeι ≫ pullback.fst f α = _
      rw [hs, hh_fst, Category.id_comp]
    · rw [Category.assoc, hp_snd]
      simp [σ]
  have hm : pullback.fst f' (Y'.fromSpecResidueField η') ≫ ν' = p ≫ h := by
    rw [← cancel_mono I.subschemeι, Category.assoc, Category.assoc]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [hh_fst, hp_fst]
    · simp only [Category.assoc]
      rw [hh_snd, ← Category.assoc p, hp_snd]
      exact hcondf
  have hgenT : ∀ t ∈ genericPoints ↥(pullback f' (Y'.fromSpecResidueField η')),
      (p ≫ h) t = genericPoint I.subscheme := by
    intro t ht
    rw [← hm, Scheme.Hom.comp_apply]
    have := Scheme.Hom.mem_genericPoints_of_flat (pullback.fst f' (Y'.fromSpecResidueField η')) ht
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at this
    rw [this, hx0]
  obtain ⟨s₂, -, hs₂⟩ := hUP (T := pullback f' (Y'.fromSpecResidueField η')) (p ≫ h) hgenT
  have hfst : pullback.fst f' (Y'.fromSpecResidueField η') = p ≫ s := by
    rw [hs₂ _ hm, hs₂ (p ≫ s) (by show (p ≫ s) ≫ ν' = p ≫ h; rw [Category.assoc, hs])]
  have hpσ : p ≫ σ = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← hfst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hp_snd, Category.id_comp]
  exact ⟨p, ⟨σ, hpσ, hσp⟩, hp_snd⟩

/-- The core comparison: if the normal scheme `X'` has the universal property of the
normalization of `Z = I.subscheme`, where `Z` is the reduced closure of the image of
`X ×_Y Spec k(Y') → X ×_Y Y'`, then the generic fibre of `f' : X' ⟶ Y'` has the field `k(Y')` as
ring of global functions, and `f'` maps the generic point of `X'` to that of `Y'`. -/
private theorem isIso_appTop_fiberToSpecResidueField_aux {k : Type u} [Field k] [CharZero k]
    {X Y Y' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    (hf : IsContraction k sY sX f) [IsNormal X] [IsIntegral Y] [IsIntegral Y'] (α : Y' ⟶ Y)
    [IsDominant α] (I : (pullback f α).IdealSheafData)
    (hI : I = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range
      (pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
        (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp))), isClosed_closure⟩)
    [IsIntegral I.subscheme]
    {X' : Scheme.{u}} [IsIntegral X'] [IsNormal X'] (ν' : X' ⟶ I.subscheme)
    (hUP : ∀ {T : Scheme.{u}} [IsNormal T] (u : T ⟶ I.subscheme),
      (∀ t ∈ genericPoints T, u t = genericPoint I.subscheme) →
      ∃! s : T ⟶ X', s ≫ ν' = u) :
    IsIso ((Scheme.ΓSpecIso (Y'.residueField (genericPoint Y'))).inv ≫
      ((ν' ≫ I.subschemeι ≫ pullback.snd f α).fiberToSpecResidueField
        (genericPoint Y')).appTop) ∧
    ∀ x ∈ genericPoints X', (ν' ≫ I.subschemeι ≫ pullback.snd f α) x = genericPoint Y' := by
  set η' := genericPoint Y' with hη'
  have hαη : α η' = genericPoint Y := apply_genericPoint_eq_genericPoint α
  let ξ : Spec (Y'.residueField η') ⟶ Y := Y'.fromSpecResidueField η' ≫ α
  have hξ : ξ (IsLocalRing.closedPoint (Y'.residueField η')) = genericPoint Y := by
    have h₁ : ∀ s : Spec (Y'.residueField η'), Y'.fromSpecResidueField η' s = η' :=
      fun s => Scheme.fromSpecResidueField_apply _ _
    exact (congrArg α (h₁ _)).trans hαη
  obtain ⟨hWi, hWn, hWΓ⟩ := isIntegral_isNormal_isIso_appTop_pullback_snd hf
    (K := Y'.residueField η') ξ hξ
  have := hWi
  have := hWn
  obtain ⟨h, hdom, hh_fst, hh_snd⟩ :=
    exists_isDominant_lift_pullback_residueField f α I hI ξ rfl
  have := hdom
  have hgenW : ∀ t ∈ genericPoints ↥(pullback f ξ), h t = genericPoint I.subscheme := by
    intro t ht
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ht
    subst ht
    exact map_genericPoint_of_isDominant h
  obtain ⟨s, hs, -⟩ := hUP (T := pullback f ξ) h hgenW
  let f' : X' ⟶ Y' := ν' ≫ I.subschemeι ≫ pullback.snd f α
  have hσc : s ≫ f' = pullback.snd f ξ ≫ Y'.fromSpecResidueField η' := by
    show s ≫ ν' ≫ I.subschemeι ≫ pullback.snd f α = _
    rw [← Category.assoc, hs, hh_snd]
  have hx0 : ν' (genericPoint X') = genericPoint I.subscheme :=
    apply_genericPoint_eq_of_apply_eq ν' (s (genericPoint ↥(pullback f ξ)))
      (by rw [← Scheme.Hom.comp_apply, hs]; exact map_genericPoint_of_isDominant h)
  have hTn : IsNormal (pullback f' (Y'.fromSpecResidueField η')) :=
    MMP.Scheme.Hom.isNormal_fiber_genericPoint f'
  have : IsIso (Y'.residue η') := isIso_residue_genericPoint Y'
  have hFlat : Flat (Y'.fromSpecResidueField η') := by
    have := flat_fromSpecStalk Y' η'
    dsimp only [Scheme.fromSpecResidueField]
    infer_instance
  obtain ⟨p, hp, hp_snd⟩ := exists_isIso_pullback_comparison f α I ν' η'
    (f' := f') rfl ξ rfl hTn hFlat hUP h hh_fst hh_snd s hs hσc hx0
  have := hp
  have hpΓ : IsIso p.appTop := inferInstanceAs (IsIso (Scheme.Γ.map p.op))
  refine ⟨?_, ?_⟩
  · have : (f'.fiberToSpecResidueField η') = p ≫ pullback.snd f ξ := hp_snd.symm
    rw [this, Scheme.Hom.comp_appTop]
    have hΓ0 : IsIso (Scheme.ΓSpecIso (Y'.residueField η')).inv := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hΓ0 (@IsIso.comp_isIso _ _ _ _ _ _ _ hWΓ hpΓ)
  · intro x hx
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact apply_genericPoint_eq_of_apply_eq f' (s (genericPoint ↥(pullback f ξ)))
      (by rw [← Scheme.Hom.comp_apply, hσc, Scheme.Hom.comp_apply]
          exact Scheme.fromSpecResidueField_apply _ _)

/-- The contraction property of the induced fibration, with the normalization `X'` of
`Z = I.subscheme` given by an isomorphism with the relative normalization of `Spec K(Z) ⟶ Z`. -/
private theorem isContraction_aux {k : Type u} [Field k] [CharZero k]
    {X Y Y' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {sY' : Y' ⟶ Spec (.of k)} {f : X ⟶ Y} (hf : IsContraction k sY sX f) [IsNormal X]
    [IsIntegral Y'] [IsNormal Y'] (hY' : Mori.IsVariety k sY') (α : Y' ⟶ Y) [IsDominant α]
    (I : (pullback f α).IdealSheafData)
    (hI : I = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range
      (pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
        (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp))), isClosed_closure⟩)
    [IsIntegral I.subscheme] {X' : Scheme.{u}} [IsIntegral X'] [IsNormal X']
    (e : X' ≅ (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization)
    [LocallyOfFiniteType ((e.hom ≫ (I.subscheme.fromSpecStalk
      (genericPoint I.subscheme)).fromNormalization ≫ I.subschemeι ≫ pullback.fst f α) ≫ sX)]
    {f' : X' ⟶ Y'}
    (hf' : f' = e.hom ≫ (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
      I.subschemeι ≫ pullback.snd f α) :
    IsContraction k sY' (f' ≫ sY') f' := by
  have hYint : IsIntegral Y := hf.isVariety_target.toIsIntegral
  have hfp : IsProper f := hf.isProper
  let j := I.subscheme.fromSpecStalk (genericPoint I.subscheme)
  let ν' : X' ⟶ I.subscheme := e.hom ≫ j.fromNormalization
  have hUP : ∀ {T : Scheme.{u}} [IsNormal T] (u : T ⟶ I.subscheme),
      (∀ t ∈ genericPoints T, u t = genericPoint I.subscheme) →
      ∃! s : T ⟶ X', s ≫ ν' = u := by
    intro T _ u hu
    exact existsUnique_lift_of_iso_integralNormalization I.subscheme e u hu
  obtain ⟨hΓ, hgen⟩ := isIso_appTop_fiberToSpecResidueField_aux hf α I hI ν' hUP
  have hf'' : f' = ν' ≫ I.subschemeι ≫ pullback.snd f α := by
    rw [hf', Category.assoc]
  rw [← hf''] at hΓ hgen
  have : IsIntegralHom j.fromNormalization := inferInstance
  have : LocallyOfFiniteType (e.hom ≫ j.fromNormalization) := by
    have h1 : LocallyOfFiniteType ((e.hom ≫ j.fromNormalization) ≫
        (I.subschemeι ≫ pullback.fst f α ≫ sX)) := by
      simpa only [Category.assoc] using ‹LocallyOfFiniteType ((e.hom ≫
        (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
        I.subschemeι ≫ pullback.fst f α) ≫ sX)›
    exact locallyOfFiniteType_of_comp (e.hom ≫ j.fromNormalization)
      (I.subschemeι ≫ pullback.fst f α ≫ sX)
  have : LocallyOfFiniteType j.fromNormalization := by
    have : j.fromNormalization = e.inv ≫ (e.hom ≫ j.fromNormalization) := by simp
    rw [this]; infer_instance
  have : IsProper j.fromNormalization := {}
  have : IsProper f' := by rw [hf']; infer_instance
  have : IsReduced X' := inferInstance
  have hc : IsIso f'.c := Stacks.SteinFactorization.isIso_c_of_isNormal f' hgen hΓ
  have := hY'.toIsSeparated
  have := hY'.toLocallyOfFiniteType
  have := hY'.toQuasiCompact
  exact
    { isVariety_target := hY'
      isVariety_source := {}
      comp_eq := rfl
      isProper := inferInstance
      isIso_app := fun U => NatIso.isIso_app_of_isIso f'.c (Opposite.op U) }

/-- **Induced fibrations of contractions are contractions.** Let `f : X ⟶ Y` be a contraction of
normal varieties over a field of characteristic zero and `α : Y' ⟶ Y` a dominant morphism from a
normal `k`-variety `Y'`. If `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X`, is the fibration induced by
`α`, then `f'` is a contraction, `X'` being a `k`-variety through `f'`. -/
@[mmp "lem_cbf_induced_fibration_contraction"]
public theorem IsInducedFibration.isContraction {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y Y' : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    {sY : Y ⟶ Spec (.of k)} {sY' : Y' ⟶ Spec (.of k)} {f : X ⟶ Y} {α : Y' ⟶ Y} {n : ℕ}
    {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    {f' : X' ⟶ Y'} {B' : RDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    (hf : IsContraction k sY sX f) (hY' : Mori.IsVariety k sY') [IsDominant α] :
    IsContraction k sY' (f' ≫ sY') f' := by
  obtain ⟨hZ, e, hνX, hf', -⟩ := h
  subst hνX
  exact isContraction_aux hf hY' α _ rfl e hf'

end MMP.Flips
