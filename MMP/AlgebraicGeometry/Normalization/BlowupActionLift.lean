module
public import MMP.AlgebraicGeometry.Resolution.Blowup.UniversalProperty
public import MMP.AlgebraicGeometry.Normalization.UniversalProperty
public import MMP.AlgebraicGeometry.Resolution.Blowup.FlatBaseChange
public import MMP.AlgebraicGeometry.Normalization.SmoothBaseChange
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftUnique

/-!
# Group actions lift uniquely to normalized blow-ups of stable ideals

Let `G` be a smooth group scheme acting on a normal scheme `Z`, with action and projection
`act, pr : G × Z ⟶ Z`, and let `J ⊆ 𝒪_Z` be a `G`-stable ideal sheaf,
`act* J · 𝒪_{G × Z} = pr* J · 𝒪_{G × Z}`. Let `b : Z' ⟶ Z` be the normalization `Z'` of the blow-up
`Bl_J Z` composed with the blow-up morphism. Then there is exactly one action of `G` on `Z'` for
which `b` is equivariant.

Uniqueness holds because `b` is an isomorphism over the dense open `Z ∖ V(J)` and is separated, so
two lifts agreeing after `b` agree on a dense open of the reduced scheme `G × Z'`. Existence comes
from the shearing automorphism `(g, z) ↦ (g, g z)` of `G × Z`: it preserves `pr* J`, hence lifts to
`G × Bl_J Z`, the blow-up of `G × Z` along `pr* J` (flat base change), and then to its
normalization `G × Z'` (smooth base change).

## Main results

* `existsUnique_modObj_normalization_blowUp`: there is a unique `G`-action on the normalized
  blow-up `Z'` making `b : Z' ⟶ Z` a morphism of `G`-schemes.

## Implementation notes

* As in `IsLogAction`, everything lives in the category `Over S` of schemes over a base `S`: the
  group is a group object `G` (`CategoryTheory.GrpObj`) with `G.hom` smooth, the action on `Z` is
  a `CategoryTheory.ModObj G Z`, the product `G × Z` is `G ⊗ Z`, `act` is `ModObj.smul` and `pr` is
  `CartesianMonoidalCategory.snd`; stability of `J` is `J.comap act = J.comap pr`.
* `Z'` is regarded as an `S`-scheme through `b`. An action on `Z'` is a `ModObj G` structure on it,
  and equivariance of `b` is `CategoryTheory.IsModHom`. The conclusion is the unique existence of
  such a structure.
* Abramovich and Temkin work over `ℂ` with `G` affine and `Z` of finite type. The statement is
  made over an arbitrary base `S`, for a smooth group scheme `G` and a locally noetherian normal
  `Z`; every quasi-coherent ideal of a locally noetherian scheme is coherent, so no further
  hypothesis on `J` is needed. The normalization `AlgebraicGeometry.Scheme.normalization` of
  `Bl_J Z` takes as argument a proof `hX` that its quasi-compact opens have finitely many
  irreducible components.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Scheme

open Limits

/-- An irreducible-component generic point of a scheme is not on an effective Cartier divisor. -/
private theorem notMem_support_of_mem_genericPoints_aux {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (hI : Stacks.Divisors.IsEffectiveCartierDivisor I) {η : Y} (hη : η ∈ genericPoints Y) :
    η ∉ I.support := by
  intro hmem
  obtain ⟨U, hU, hηU, f, hf, hspan⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI η
  have hmem' := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hηU).1 hmem
  have himg : η ∈ hU.fromSpec '' PrimeSpectrum.zeroLocus (I.ideal ⟨U, hU⟩ : Set Γ(Y, U)) := by
    rw [hU.fromSpec_image_zeroLocus]
    exact ⟨hmem', hηU⟩
  obtain ⟨p, hp, hpη⟩ := himg
  have hinj : Function.Injective hU.fromSpec := hU.isOpenImmersion_fromSpec.base_open.injective
  have hfp : f ∈ p.asIdeal := by
    have : f ∈ (I.ideal ⟨U, hU⟩ : Set Γ(Y, U)) := by
      rw [hspan]
      exact Ideal.subset_span rfl
    exact hp this
  have hmin : p.asIdeal ∈ _root_.minimalPrimes Γ(Y, U) := by
    refine ⟨⟨p.isPrime, bot_le⟩, fun q hq hqp => ?_⟩
    have h1 : (⟨q, hq.1⟩ : PrimeSpectrum Γ(Y, U)) ≤ p := hqp
    have h2 := (PrimeSpectrum.le_iff_specializes _ _).1 h1
    have h3 : hU.fromSpec ⟨q, hq.1⟩ ⤳ η := by
      rw [← hpη]
      exact h2.map hU.fromSpec.continuous
    have h4 := (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq η).1 hη _ h3
    have h5 : (⟨q, hq.1⟩ : PrimeSpectrum Γ(Y, U)) = p := hinj (h4.trans hpη.symm)
    exact (congrArg PrimeSpectrum.asIdeal h5).ge
  have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hmin
  exact Set.disjoint_left.1 hdisj hfp hf.mem_nonZeroDivisors

/-- A set containing all generic points of irreducible components of a quasi-sober space is
dense. -/
private theorem dense_of_genericPoints_subset_aux {Y : Type*} [TopologicalSpace Y] [QuasiSober Y]
    {U : Set Y} (h : genericPoints Y ⊆ U) : Dense U := by
  intro x
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hηmem : η ∈ genericPoints Y := by
    change closure {η} ∈ irreducibleComponents Y
    rw [hη.def]
    exact irreducibleComponent_mem_irreducibleComponents x
  have hx : x ∈ irreducibleComponent x := mem_irreducibleComponent
  rw [← hη.def] at hx
  exact closure_mono (Set.singleton_subset_iff.2 (h hηmem)) hx

/-- The preimage of the complement of the centre in the normalized blow-up is dense. -/
private theorem dense_normalization_preimage_compl_support_aux {X : Scheme.{u}}
    (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    Dense ((((blowUp J).normalization hX ≫ blowUpToBase J) ⁻¹ᵁ J.support.compl :
      ((blowUp J).normalizationScheme hX).Opens) : Set ((blowUp J).normalizationScheme hX)) := by
  refine dense_of_genericPoints_subset_aux fun z hz => ?_
  have hη := Scheme.normalization_mem_genericPoints _ hX hz
  have h1 := notMem_support_of_mem_genericPoints_aux (J.comap (blowUpToBase J))
    (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal J) hη
  rwa [Scheme.IdealSheafData.support_comap] at h1

/-- A morphism that keeps an ideal sheaf stable lifts to the blow-up, as an isomorphism. -/
private theorem exists_iso_blowUp_of_comap_eq_aux {X : Scheme.{u}} (K : X.IdealSheafData)
    (σ : X ⟶ X) [IsIso σ] (hσ : K.comap σ = K) :
    ∃ σ' : blowUp K ⟶ blowUp K, IsIso σ' ∧ σ' ≫ blowUpToBase K = blowUpToBase K ≫ σ := by
  have hK : Stacks.Divisors.IsEffectiveCartierDivisor (K.comap (blowUpToBase K)) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal K
  have hτ : K.comap (inv σ) = K := by
    conv_lhs => rw [← hσ]
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hc : ∀ (τ : X ⟶ X), K.comap τ = K →
      Stacks.Divisors.IsEffectiveCartierDivisor (K.comap (blowUpToBase K ≫ τ)) := by
    intro τ hτ
    rwa [Scheme.IdealSheafData.comap_comp, hτ]
  obtain ⟨s, hs, -⟩ := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K ≫ σ) (hc σ hσ)
  obtain ⟨t, ht, -⟩ := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K ≫ inv σ) (hc _ hτ)
  have hid := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K) hK
  refine ⟨s, ⟨t, ?_, ?_⟩, hs⟩
  · exact hid.unique (by rw [Category.assoc, ht, ← Category.assoc, hs, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]) (Category.id_comp _)
  · exact hid.unique (by rw [Category.assoc, hs, ← Category.assoc, ht, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]) (Category.id_comp _)

/-- **Lifting a shear to the normalized blow-up.** Let `pr : P ⟶ X` be smooth and `σ` an
automorphism of `P` with `σ* pr* J = pr* J`. If `T` is the fibre product of `pr` and the normalized
blow-up `b` of `X` along `J`, then `σ ≫ pr` lifts along `b`. -/
private theorem exists_lift_of_shear_aux {X P T : Scheme.{u}} (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (pr : P ⟶ X) [Smooth pr] (σ : P ⟶ P) [IsIso σ] (hσ : J.comap (σ ≫ pr) = J.comap pr)
    (p₁ : T ⟶ P) (p₂ : T ⟶ (blowUp J).normalizationScheme hX)
    (hT : IsPullback p₁ p₂ pr ((blowUp J).normalization hX ≫ blowUpToBase J)) :
    ∃ a : T ⟶ (blowUp J).normalizationScheme hX,
      a ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) = p₁ ≫ σ ≫ pr := by
  obtain ⟨h, hpb⟩ := exists_isPullback_blowUpToBase_comap_of_flat pr J
  have : Smooth h := MorphismProperty.of_isPullback hpb inferInstance
  have hX₂ := finite_irreducibleComponents_of_smooth h hX
  obtain ⟨e, he⟩ := exists_iso_pullback_normalization_of_smooth h hX hX₂
  have hKσ : (J.comap pr).comap σ = J.comap pr := by
    rwa [← Scheme.IdealSheafData.comap_comp]
  obtain ⟨σ', hσ'iso, hσ'⟩ := exists_iso_blowUp_of_comap_eq_aux (J.comap pr) σ hKσ
  haveI : IsNormal ((blowUp (J.comap pr)).normalizationScheme hX₂) :=
    Scheme.isNormal_normalizationScheme _ hX₂
  obtain ⟨σN, hσN, -⟩ := existsUnique_lift_normalization hX₂
    ((blowUp (J.comap pr)).normalization hX₂ ≫ σ') (fun η hη => by
      have := Scheme.normalization_mem_genericPoints _ hX₂ hη
      rw [Scheme.Hom.comp_apply]; exact mem_genericPoints_of_flat σ' this)
  have hpbb : IsPullback (pullback.fst h ((blowUp J).normalization hX) ≫ blowUpToBase (J.comap pr))
      (pullback.snd h ((blowUp J).normalization hX)) pr
      ((blowUp J).normalization hX ≫ blowUpToBase J) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback h ((blowUp J).normalization hX)) hpb
  let ε := hT.isoIsPullback _ _ hpbb
  refine ⟨ε.hom ≫ (e.hom ≫ σN ≫ e.inv) ≫ pullback.snd h ((blowUp J).normalization hX), ?_⟩
  have hε1 : ε.hom ≫ (pullback.fst h ((blowUp J).normalization hX) ≫ blowUpToBase (J.comap pr))
      = p₁ := IsPullback.isoIsPullback_hom_fst _ _ hT hpbb
  have hinv : e.inv ≫ pullback.fst h ((blowUp J).normalization hX) =
      (blowUp (J.comap pr)).normalization hX₂ := by
    rw [Iso.inv_comp_eq]; exact he.symm
  calc _ = ε.hom ≫ e.hom ≫ σN ≫ e.inv ≫ (pullback.snd h ((blowUp J).normalization hX) ≫
        (blowUp J).normalization hX) ≫ blowUpToBase J := by simp only [Category.assoc]
    _ = ε.hom ≫ e.hom ≫ σN ≫ e.inv ≫ pullback.fst h ((blowUp J).normalization hX) ≫
        blowUpToBase (J.comap pr) ≫ pr := by
      rw [← pullback.condition (f := h) (g := (blowUp J).normalization hX)]
      simp only [Category.assoc, hpb.w]
    _ = ε.hom ≫ e.hom ≫ σN ≫ (blowUp (J.comap pr)).normalization hX₂ ≫
        blowUpToBase (J.comap pr) ≫ pr := by rw [reassoc_of% hinv]
    _ = ε.hom ≫ e.hom ≫ (blowUp (J.comap pr)).normalization hX₂ ≫ σ' ≫
        blowUpToBase (J.comap pr) ≫ pr := by rw [reassoc_of% hσN]
    _ = ε.hom ≫ pullback.fst h ((blowUp J).normalization hX) ≫ blowUpToBase (J.comap pr) ≫ σ ≫
        pr := by rw [reassoc_of% hσ', reassoc_of% he]
    _ = p₁ ≫ σ ≫ pr := by rw [← hε1]; simp only [Category.assoc]

/-- **Uniqueness of lifts to the normalized blow-up.** Two morphisms into the normalized blow-up
which agree after the normalized blow-up morphism agree, provided the source is reduced and its
points over the complement of the centre are dense; the latter follows if the source maps by an
open map `q` to the normalized blow-up with the same preimage of the complement of the centre. -/
private theorem ext_of_comp_normalization_aux {X : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    {W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (q f₁ f₂ : W ⟶ (blowUp J).normalizationScheme hX) (hq : IsOpenMap q)
    (h : f₁ ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      f₂ ≫ ((blowUp J).normalization hX ≫ blowUpToBase J))
    (hd : (f₁ ≫ ((blowUp J).normalization hX ≫ blowUpToBase J)) ⁻¹ᵁ J.support.compl =
      (q ≫ ((blowUp J).normalization hX ≫ blowUpToBase J)) ⁻¹ᵁ J.support.compl) :
    f₁ = f₂ := by
  have hdense : Dense (((f₁ ≫ ((blowUp J).normalization hX ≫ blowUpToBase J)) ⁻¹ᵁ
      J.support.compl : W.Opens) : Set W) := by
    rw [hd]
    exact (dense_normalization_preimage_compl_support_aux J hX).preimage hq
  exact ext_of_comp_normalizedBlowUp J hX (f₁ ≫ ((blowUp J).normalization hX ≫ blowUpToBase J))
    hdense rfl h.symm

end Scheme

section OverBase

open Limits MonObj

attribute [local instance] Hom.group in
/-- The shearing morphism `(g, x) ↦ (g, g • x)` of `G ⊗ X` is an isomorphism for a group object
`G` acting on `X`, with inverse `(g, x) ↦ (g, g⁻¹ • x)`. -/
private theorem isIso_lift_fst_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] :
    IsIso (lift (fst G X) (ModObj.smul (M := G) (X := X))) := by
  have key3 : ∀ {Y Z : C} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  refine ⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, key3, Category.id_comp, GrpObj.comp_inv, lift_fst, lift_snd,
        hs]
      exact inv_smul_smul _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Hom.smul_def]
      exact smul_inv_smul _ _

private theorem smooth_snd_left_aux {S : Scheme.{u}} (V W : Over S) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (pullback.snd V.hom W.hom)
  infer_instance

/-- The square exhibiting `G ⊗ Q` as the fibre product of `G ⊗ X ⟶ X` and `Q ⟶ X`. -/
private theorem isPullback_whiskerLeft_left_aux {S : Scheme.{u}} (G : Over S) {Q X : Over S}
    (j : Q ⟶ X) : IsPullback (G ◁ j).left (snd G Q).left (snd G X).left j.left := by
  refine IsPullback.of_right (h₁₂ := (fst G X).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_ ?_
  · have h1 : (G ◁ j).left ≫ (fst G X).left = (fst G Q).left :=
      congrArg Over.Hom.left (whiskerLeft_fst G j)
    rw [h1, Over.w j, Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  · exact congrArg Over.Hom.left (whiskerLeft_snd G j)
  · rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _

/-- The normalized blow-up `Z'` of `Z` along `J`, as a scheme over `S` through `Z`. -/
private noncomputable abbrev normOver {S : Scheme.{u}} (Z : Over S) (J : Z.left.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) : Over S :=
  Over.mk ((blowUp J).normalization hX ≫ blowUpToBase J ≫ Z.hom)

/-- The normalized blow-up morphism `Z' ⟶ Z` in `Over S`. -/
private noncomputable abbrev normHom {S : Scheme.{u}} (Z : Over S) (J : Z.left.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) : normOver Z J hX ⟶ Z :=
  Over.homMk ((blowUp J).normalization hX ≫ blowUpToBase J)

/-- **Uniqueness of lifts, over the base.** Two morphisms into `Z'` which agree after `Z' ⟶ Z`
agree, provided they have a reduced source mapping openly to `Z'` and the preimages of the
complement of `J` agree, which holds for a `G`-stable `J`. -/
private theorem ext_over_aux {S : Scheme.{u}} (G : Over S) [GrpObj G] (Z : Over S) [ModObj G Z]
    [IsLocallyNoetherian Z.left] [IsNormal Z.left] (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (U : Over S) [AlgebraicGeometry.IsReduced U.left] (q : U ⟶ normOver Z J hX)
    (hq : IsOpenMap q.left) (u : U ⟶ G ⊗ Z) (hu : u ≫ snd G Z = q ≫ normHom Z J hX)
    {f₁ f₂ : U ⟶ normOver Z J hX}
    (h₁ : f₁ ≫ normHom Z J hX = u ≫ ModObj.smul (M := G) (X := Z))
    (h₂ : f₂ ≫ normHom Z J hX = u ≫ ModObj.smul (M := G) (X := Z)) : f₁ = f₂ := by
  have e₁ : f₁.left ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      u.left ≫ (ModObj.smul (M := G) (X := Z)).left := congrArg Over.Hom.left h₁
  have e₂ : f₂.left ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      u.left ≫ (ModObj.smul (M := G) (X := Z)).left := congrArg Over.Hom.left h₂
  have e₃ : q.left ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      u.left ≫ (snd G Z).left := (congrArg Over.Hom.left hu).symm
  have hsupp : ∀ p, (ModObj.smul (M := G) (X := Z)).left p ∈ J.support ↔
      (snd G Z).left p ∈ J.support := by
    intro p
    have h1 : ∀ (f : (G ⊗ Z).left ⟶ Z.left) (p : (G ⊗ Z).left),
        p ∈ (J.comap f).support ↔ f p ∈ J.support := fun f p => by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : p ∈ (J.comap (ModObj.smul (M := G) (X := Z)).left).support ↔
        p ∈ (J.comap (snd G Z).left).support := by rw [hJ]
    exact ((h1 _ p).symm.trans h2).trans (h1 _ p)
  apply Over.OverMorphism.ext
  refine ext_of_comp_normalization_aux J hX q.left f₁.left f₂.left hq (e₁.trans e₂.symm) ?_
  rw [e₁, e₃]
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  exact not_congr (hsupp (u.left x))

/-- The action map lifts along the normalized blow-up morphism. -/
private theorem exists_smul_lift_normOver_aux {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Smooth G.hom] (Z : Over S) [ModObj G Z] (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    ∃ a : G ⊗ normOver Z J hX ⟶ normOver Z J hX,
      a ≫ normHom Z J hX = (G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z) := by
  haveI hsmG : Smooth (snd G Z).left := smooth_snd_left_aux G Z
  haveI hshear := isIso_lift_fst_smul_aux G Z
  haveI : IsIso (lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left := inferInstance
  have hσpr : (lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      (ModObj.smul (M := G) (X := Z)).left := by
    have := congrArg Over.Hom.left (lift_snd (fst G Z) (ModObj.smul (M := G) (X := Z)))
    simpa using this
  have hσ : J.comap ((lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left) =
      J.comap (snd G Z).left := by rwa [hσpr]
  have hT := isPullback_whiskerLeft_left_aux G (normHom Z J hX)
  obtain ⟨a, ha⟩ := exists_lift_of_shear_aux J hX (snd G Z).left
    (lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left hσ (G ◁ normHom Z J hX).left
    (snd G (normOver Z J hX)).left hT
  have ha' : a ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      ((G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z)).left := by
    rw [ha, hσpr]; rfl
  refine ⟨Over.homMk a (by
    have h2 := Over.w ((G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z))
    rw [← ha'] at h2
    have h3 : a ≫ ((blowUp J).normalization hX ≫ blowUpToBase J ≫ Z.hom) =
        (G ⊗ normOver Z J hX).hom := by simpa only [Category.assoc] using h2
    exact h3), Over.OverMorphism.ext ha'⟩

/-- The lifted action satisfies the unit axiom. -/
private theorem one_smul_normOver_aux {S : Scheme.{u}} (G : Over S) [GrpObj G] (Z : Over S)
    [ModObj G Z] [IsLocallyNoetherian Z.left] [IsNormal Z.left] (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (a' : G ⊗ normOver Z J hX ⟶ normOver Z J hX)
    (ha'' : a' ≫ normHom Z J hX = (G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z)) :
    (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ normOver Z J hX ≫ a' =
      (λ_ (normOver Z J hX)).hom := by
  haveI hred : AlgebraicGeometry.IsReduced (normOver Z J hX).left :=
    (inferInstance : AlgebraicGeometry.IsReduced ((blowUp J).normalizationScheme hX))
  haveI hiso : IsIso (λ_ (normOver Z J hX)).hom.left := inferInstance
  haveI : IsOpenImmersion (λ_ (normOver Z J hX)).hom.left := inferInstance
  haveI : AlgebraicGeometry.IsReduced (𝟙_ (Over S) ⊗ normOver Z J hX).left :=
    @isReduced_of_isOpenImmersion _ _ (λ_ (normOver Z J hX)).hom.left _ hred
  refine ext_over_aux G Z J hJ hX _ (λ_ (normOver Z J hX)).hom
    (Scheme.Hom.isOpenEmbedding (λ_ (normOver Z J hX)).hom.left).isOpenMap
    ((MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ normOver Z J hX ≫ G ◁ normHom Z J hX) ?_ ?_ ?_
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, whiskerRight_snd, leftUnitor_hom]
  · rw [Category.assoc, ha'', ← Category.assoc]
  · calc (λ_ (normOver Z J hX)).hom ≫ normHom Z J hX
        = 𝟙_ (Over S) ◁ normHom Z J hX ≫ (λ_ Z).hom := (leftUnitor_naturality _).symm
      _ = 𝟙_ (Over S) ◁ normHom Z J hX ≫
          (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Z ≫ ModObj.smul (M := G) (X := Z) := by
        rw [ModObj.one_smul_self G Z]
      _ = ((MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ normOver Z J hX ≫ G ◁ normHom Z J hX) ≫
          ModObj.smul (M := G) (X := Z) := by
        rw [← whisker_exchange, Category.assoc]

/-- The lifted action satisfies the associativity axiom. -/
private theorem mul_smul_normOver_aux {S : Scheme.{u}} (G : Over S) [GrpObj G] [Smooth G.hom]
    (Z : Over S) [ModObj G Z] [IsLocallyNoetherian Z.left] [IsNormal Z.left]
    (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (a' : G ⊗ normOver Z J hX ⟶ normOver Z J hX)
    (ha'' : a' ≫ normHom Z J hX = (G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z)) :
    (MonObj.mul : G ⊗ G ⟶ G) ▷ normOver Z J hX ≫ a' =
      (α_ G G (normOver Z J hX)).hom ≫ G ◁ a' ≫ a' := by
  haveI : IsNormal (normOver Z J hX).left := Scheme.isNormal_normalizationScheme _ hX
  haveI hGG : Smooth (G ⊗ G).hom := by
    have h1 : (G ⊗ G).hom = (snd G G).left ≫ G.hom := (Over.w (snd G G)).symm
    rw [h1]
    haveI := smooth_snd_left_aux G G
    infer_instance
  haveI hsm : Smooth (snd (G ⊗ G) (normOver Z J hX)).left := smooth_snd_left_aux _ _
  haveI : IsNormal ((G ⊗ G) ⊗ normOver Z J hX).left :=
    isNormal_of_smooth (snd (G ⊗ G) (normOver Z J hX)).left
  haveI : UniversallyOpen (snd (G ⊗ G) (normOver Z J hX)).left := UniversallyOpen.of_flat _
  refine ext_over_aux G Z J hJ hX ((G ⊗ G) ⊗ normOver Z J hX) (snd (G ⊗ G) (normOver Z J hX))
    (snd (G ⊗ G) (normOver Z J hX)).left.isOpenMap
    ((G ⊗ G) ◁ normHom Z J hX ≫ (MonObj.mul : G ⊗ G ⟶ G) ▷ Z) ?_ ?_ ?_
  · rw [Category.assoc, whiskerRight_snd, whiskerLeft_snd]
  · rw [Category.assoc, ha'', ← Category.assoc, whisker_exchange]
  · have hmulZ := ModObj.mul_smul_self G Z
    calc ((α_ G G (normOver Z J hX)).hom ≫ G ◁ a' ≫ a') ≫ normHom Z J hX
        = (α_ G G (normOver Z J hX)).hom ≫ G ◁ a' ≫ a' ≫ normHom Z J hX := by
          simp only [Category.assoc]
      _ = (α_ G G (normOver Z J hX)).hom ≫ G ◁ a' ≫ G ◁ normHom Z J hX ≫
          ModObj.smul (M := G) (X := Z) := by rw [ha'']
      _ = (α_ G G (normOver Z J hX)).hom ≫ G ◁ (a' ≫ normHom Z J hX) ≫
          ModObj.smul (M := G) (X := Z) := by rw [whiskerLeft_comp, Category.assoc]
      _ = (α_ G G (normOver Z J hX)).hom ≫ G ◁ (G ◁ normHom Z J hX ≫
          ModObj.smul (M := G) (X := Z)) ≫ ModObj.smul (M := G) (X := Z) := by rw [ha'']
      _ = (α_ G G (normOver Z J hX)).hom ≫ G ◁ (G ◁ normHom Z J hX) ≫ G ◁
          ModObj.smul (M := G) (X := Z) ≫ ModObj.smul (M := G) (X := Z) := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = ((G ⊗ G) ◁ normHom Z J hX ≫ (α_ G G Z).hom) ≫ G ◁
          ModObj.smul (M := G) (X := Z) ≫ ModObj.smul (M := G) (X := Z) := by
          rw [associator_naturality_right]; simp only [Category.assoc]
      _ = ((G ⊗ G) ◁ normHom Z J hX ≫ (MonObj.mul : G ⊗ G ⟶ G) ▷ Z) ≫
          ModObj.smul (M := G) (X := Z) := by
          rw [Category.assoc, ← hmulZ, ← Category.assoc, Category.assoc]

/-- Any action on `Z'` making the normalized blow-up morphism equivariant is the lifted one. -/
private theorem smul_eq_of_isModHom_normOver_aux {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Smooth G.hom] (Z : Over S) [ModObj G Z] [IsLocallyNoetherian Z.left] [IsNormal Z.left]
    (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (a' : G ⊗ normOver Z J hX ⟶ normOver Z J hX)
    (ha'' : a' ≫ normHom Z J hX = (G ◁ normHom Z J hX) ≫ ModObj.smul (M := G) (X := Z))
    (m : ModObj G (normOver Z J hX)) (hm : IsModHom G (normHom Z J hX)) : m.smul = a' := by
  haveI : IsNormal (normOver Z J hX).left := Scheme.isNormal_normalizationScheme _ hX
  haveI hsm : Smooth (snd G (normOver Z J hX)).left := smooth_snd_left_aux _ _
  haveI : IsNormal (G ⊗ normOver Z J hX).left :=
    isNormal_of_smooth (snd G (normOver Z J hX)).left
  haveI : UniversallyOpen (snd G (normOver Z J hX)).left := UniversallyOpen.of_flat _
  letI := m
  refine ext_over_aux G Z J hJ hX (G ⊗ normOver Z J hX) (snd G (normOver Z J hX))
    (snd G (normOver Z J hX)).left.isOpenMap (G ◁ normHom Z J hX) ?_ ?_ ha''
  · exact whiskerLeft_snd G _
  · exact hm.smul_hom

end OverBase

/-- **Actions lift uniquely to normalized blow-ups of stable ideals.** Let a smooth group scheme
`G` over `S` act on a locally noetherian normal `S`-scheme `Z`, and let `J` be an ideal sheaf on
`Z` with `act* J = pr* J` on `G × Z`. Let `b : Z' ⟶ Z` be the normalization of `Bl_J Z` followed by
the blow-up morphism, and regard `Z'` as an `S`-scheme through `b`. Then there is exactly one
action of `G` on `Z'` for which `b` is `G`-equivariant. -/
@[mmp "lem_tzn1_qt_normalized_blowup_action"]
public theorem existsUnique_modObj_normalization_blowUp {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Smooth G.hom] (Z : Over S) [ModObj G Z] [IsLocallyNoetherian Z.left] [IsNormal Z.left]
    (J : Z.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := Z)).left = J.comap (snd G Z).left)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    ∃! _ : ModObj G (Over.mk ((blowUp J).normalization hX ≫ blowUpToBase J ≫ Z.hom)),
      IsModHom G (Over.homMk ((blowUp J).normalization hX ≫ blowUpToBase J) :
        Over.mk ((blowUp J).normalization hX ≫ blowUpToBase J ≫ Z.hom) ⟶ Z) := by
  classical
  obtain ⟨a', ha''⟩ := exists_smul_lift_normOver_aux G Z J hJ hX
  letI inst : ModObj G (normOver Z J hX) :=
    ⟨a', one_smul_normOver_aux G Z J hJ hX a' ha'', mul_smul_normOver_aux G Z J hJ hX a' ha''⟩
  refine ⟨inst, ⟨ha''⟩, fun m hm => ?_⟩
  have := smul_eq_of_isModHom_normOver_aux G Z J hJ hX a' ha'' m hm
  cases m
  dsimp only at this
  subst this
  rfl

end MMP
