module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.ConstructibleAssociatedPointsLocusSpreadOut

/-!
# The function field of an induced fibration

Let `f : X ⟶ Y` be a contraction of normal varieties over a field `k` of characteristic zero and
`α : Y' ⟶ Y` a dominant, generically finite morphism from a normal integral scheme. If
`f' : (X', B') → Y'`, with `ν_X : X' ⟶ X`, is the fibration induced by `α` (`IsInducedFibration`),
then `f'` is dominant and the ring homomorphism `k(X) ⊗_{k(Y)} k(Y') → k(X')`,
`a ⊗ c ↦ ν_X^* a · f'^* c`, is an isomorphism.

Indeed, with `Z` the closure of the image of `F = X ×_Y Spec k(Y')` in `X ×_Y Y'`, `F` is the base
change of the geometrically integral generic fibre of `f` to `k(Y')`, hence integral, and its
generic point maps to that of `Z`, so `k(Z) = k(F)`. For an affine open `Spec R` of the generic
fibre, `k(F)` is the fraction field of `R ⊗_{k(Y)} k(Y')`, which contains the domain
`k(X) ⊗_{k(Y)} k(Y')`; the latter is finite-dimensional over `k(X)`, hence a field, and so equals
`k(F)`. Finally the normalization `X' → Z` is birational.

## Main results

* `IsInducedFibration.exists_ringEquiv_tensorProduct_functionField`: `f'` is dominant and
  `a ⊗ c ↦ ν_X^* a · f'^* c` is a ring isomorphism `k(X) ⊗_{k(Y)} k(Y') ≃ k(X')`.

## Implementation notes

The tensor product is formed for the `k(Y)`-algebra structures on `k(X)` and `k(Y')` given by
`f^*` and `α^*`. The statement that the homomorphism `a ⊗ c ↦ ν_X^* a · f'^* c` is an isomorphism
is expressed as the existence of a ring isomorphism taking these values on pure tensors; such an
isomorphism is the homomorphism, since pure tensors span. The dominance of `f'`, which is needed
for `f'^*` to be defined, is part of the conclusion. The dominance of `f` is a hypothesis (it
follows from `f` being a contraction). The generic finiteness of `α` is the finiteness of `k(Y')`
over `k(Y)`. [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace MMP.Flips

open MMP.Mori

private lemma isPreimmersion_specTensorTo {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (T : Scheme.Pullback.Triplet f g) : IsPreimmersion T.SpecTensorTo := by
  set ρx : S.residueField T.s ⟶ X.residueField T.x :=
    (Scheme.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x with hρx
  set ρy : S.residueField T.s ⟶ Y.residueField T.y :=
    (Scheme.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y with hρy
  have hax : Spec.map ρx ≫ S.fromSpecResidueField T.s = X.fromSpecResidueField T.x ≫ f := by
    rw [hρx, Spec.map_comp, Category.assoc]
    simp [Scheme.residueFieldCongr_inv, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hay : Spec.map ρy ≫ S.fromSpecResidueField T.s = Y.fromSpecResidueField T.y ≫ g := by
    rw [hρy, Spec.map_comp, Category.assoc]
    simp [Scheme.residueFieldCongr_inv, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hP : IsPullback (Spec.map (pushout.inl ρx ρy)) (Spec.map (pushout.inr ρx ρy))
      (Spec.map ρx) (Spec.map ρy) := isPullback_SpecMap_pushout ρx ρy
  have hP' : IsPullback (Spec.map (pushout.inl ρx ρy)) (Spec.map (pushout.inr ρx ρy))
      (X.fromSpecResidueField T.x ≫ f) (Y.fromSpecResidueField T.y ≫ g) := by
    rw [← hax, ← hay]
    exact IsPullback.of_isLimit
      (PullbackCone.isLimitOfCompMono (Spec.map ρx) (Spec.map ρy) (S.fromSpecResidueField T.s)
        (PullbackCone.mk _ _ hP.w) hP.isLimit)
  let e : Spec T.tensor ≅
      pullback (X.fromSpecResidueField T.x ≫ f) (Y.fromSpecResidueField T.y ≫ g) :=
    hP'.isoPullback
  have key : T.SpecTensorTo = e.hom ≫
      pullback.map (X.fromSpecResidueField T.x ≫ f) (Y.fromSpecResidueField T.y ≫ g) f g
        (X.fromSpecResidueField T.x) (Y.fromSpecResidueField T.y) (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp only [Scheme.Pullback.Triplet.specTensorTo_fst, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) (hP'.isoPullback_hom_fst)).symm
    · simp only [Scheme.Pullback.Triplet.specTensorTo_snd, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) (hP'.isoPullback_hom_snd)).symm
  rw [key]
  haveI : IsPreimmersion
      (pullback.map (X.fromSpecResidueField T.x ≫ f) (Y.fromSpecResidueField T.y ≫ g) f g
        (X.fromSpecResidueField T.x) (Y.fromSpecResidueField T.y) (𝟙 S) (by simp) (by simp)) := by
    haveI : MorphismProperty.IsStableUnderComposition @IsPreimmersion :=
      ⟨fun f g (hf : IsPreimmersion f) (hg : IsPreimmersion g) => IsPreimmersion.comp f g⟩
    exact MorphismProperty.pullbackMap (P := @IsPreimmersion) inferInstance inferInstance rfl rfl
  haveI : IsOpenImmersion e.hom := inferInstance
  exact IsPreimmersion.comp _ _

private lemma isField_of_fibre {R : Type u} [CommRing R] [IsArtinianRing R] [IsReduced R]
    {P Z : Scheme.{u}} [IrreducibleSpace Z] (ι : Z ⟶ P) [IsClosedImmersion ι]
    (ε : Spec (.of R) ⟶ P) [IsPreimmersion ε]
    (hrange : ∀ q, ε q ∈ Set.range ι) (q₀ : Spec (.of R))
    (hq₀ : ε q₀ = ι (genericPoint Z)) : IsField R := by
  haveI : Surjective (pullback.snd ι ε) := by
    refine ⟨fun q => ?_⟩
    have : q ∈ Set.range (pullback.snd ι ε) := by
      rw [Scheme.Pullback.range_snd]; exact hrange q
    exact this
  haveI : IsIso (pullback.snd ι ε) := isIso_of_isClosedImmersion_of_surjective _
  set c : Spec (.of R) ⟶ Z := inv (pullback.snd ι ε) ≫ pullback.fst ι ε with hc
  haveI : IsPreimmersion c := by
    haveI : IsPreimmersion (inv (pullback.snd ι ε)) := inferInstance
    exact IsPreimmersion.comp _ _
  have hcι : c ≫ ι = ε := by
    rw [hc, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  have hcq₀ : c q₀ = genericPoint Z := by
    have h1 : ι (c q₀) = ι (genericPoint Z) := by
      rw [← hq₀, ← hcι]; rfl
    exact (IsPreimmersion.isEmbedding ι).injective h1
  let p₀ : PrimeSpectrum R := q₀
  have huniq : ∀ q : PrimeSpectrum R, p₀ = q := by
    intro q
    have h1 : c q₀ ⤳ c q := by rw [hcq₀]; exact genericPoint_specializes _
    have h2 : p₀ ⤳ q := ((IsPreimmersion.isEmbedding c).isInducing.specializes_iff).1 h1
    have h3 : p₀ ≤ q := (PrimeSpectrum.le_iff_specializes _ _).2 h2
    haveI := IsArtinianRing.isMaximal_of_isPrime p₀.asIdeal
    exact PrimeSpectrum.ext (Ideal.IsMaximal.eq_of_le inferInstance q.isPrime.ne_top h3)
  haveI : IsLocalRing R := by
    refine IsLocalRing.of_unique_max_ideal ⟨p₀.asIdeal, ?_, ?_⟩
    · exact IsArtinianRing.isMaximal_of_isPrime _
    · intro m hm
      have := huniq ⟨m, hm.isPrime⟩
      exact (congrArg PrimeSpectrum.asIdeal this).symm
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing R

private lemma exists_tensor_equiv_pushout {F E E' A B C : CommRingCat.{u}}
    [Algebra F E] [Algebra F E'] (ρ₁ : A ⟶ B) (ρ₂ : A ⟶ C) (eF : F ≅ A) (eE : E ≅ B) (eE' : E' ≅ C)
    (h₁ : CommRingCat.ofHom (algebraMap F E) ≫ eE.hom = eF.hom ≫ ρ₁)
    (h₂ : CommRingCat.ofHom (algebraMap F E') ≫ eE'.hom = eF.hom ≫ ρ₂) :
    ∃ θ : (E ⊗[F] E') ≃+* (pushout ρ₁ ρ₂ : CommRingCat.{u}),
      (∀ a : E, θ (a ⊗ₜ 1) = pushout.inl ρ₁ ρ₂ (eE.hom a)) ∧
      (∀ c : E', θ (1 ⊗ₜ c) = pushout.inr ρ₁ ρ₂ (eE'.hom c)) := by
  have H := CommRingCat.isPushout_tensorProduct F E E'
  have H' : IsPushout ρ₁ ρ₂
      (eE.inv ≫ CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := E) (B := E')))
      (eE'.inv ≫ CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := E')).toRingHom) := by
    refine IsPushout.of_iso H eF eE eE' (Iso.refl _) h₁ h₂ ?_ ?_
    · simp
    · simp
  refine ⟨(H'.isoPushout).commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro a
    have := ConcreteCategory.congr_hom (H'.inl_isoPushout_hom) (eE.hom a)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply] at this
    exact this
  · intro c
    have := ConcreteCategory.congr_hom (H'.inr_isoPushout_hom) (eE'.hom c)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply] at this
    exact this

private lemma snd_apply_eq_generic {X Y Y' Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Y'] {f : X ⟶ Y} {α : Y' ⟶ Y} [IsDominant f] [IsDominant α] [IrreducibleSpace Z]
    (ι : Z ⟶ pullback f α)
    (H1 : ∀ t : ↥(pullback f α), pullback.snd f α t = genericPoint Y' → t ∈ Set.range ι) :
    pullback.snd f α (ι (genericPoint Z)) = genericPoint Y' := by
  obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := α)
    (genericPoint X) (genericPoint Y')
    ((apply_genericPoint_eq_genericPoint f).trans (apply_genericPoint_eq_genericPoint α).symm)
  obtain ⟨z, hz⟩ := H1 t ht
  have h1 : ι (genericPoint Z) ⤳ t := by
    rw [← hz]; exact (genericPoint_specializes z).map ι.continuous
  have h2 : pullback.snd f α (ι (genericPoint Z)) ⤳ genericPoint Y' := by
    rw [← ht]; exact h1.map (pullback.snd f α).continuous
  have h3 : IsGenericPoint (pullback.snd f α (ι (genericPoint Z))) (Set.univ : Set Y') := by
    rw [isGenericPoint_def]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (genericPoint_spec Y').def]
    exact h2.closure_subset
  exact h3.eq (genericPoint_spec Y')

private lemma isDominant_of_apply_generic {V W : Scheme.{u}} [IrreducibleSpace V]
    [IrreducibleSpace W] (g : V ⟶ W) (h : g (genericPoint V) = genericPoint W) :
    IsDominant g := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (genericPoint_spec W).def]
  exact closure_mono (Set.singleton_subset_iff.2 ⟨genericPoint V, h⟩)

private lemma isIso_residue_generic (V : Scheme.{u}) [IsIntegral V] :
    IsIso (V.residue (genericPoint V)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨(IsLocalRing.residue V.functionField).injective, V.residue_surjective _⟩

/-- The identification of the function field with the residue field at a point equal to the
generic point. -/
private noncomputable def genIso (V : Scheme.{u}) [IsIntegral V] (v : V)
    (hv : v = genericPoint V) : V.functionField ≅ V.residueField v :=
  haveI : IsIso (V.residue v) := by subst hv; exact isIso_residue_generic V
  (V.presheaf.stalkCongr (Inseparable.of_eq hv.symm)) ≪≫ asIso (V.residue v)

private lemma genIso_square {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] (x : X) (hx : x = genericPoint X) (s : Y) (hs : s = genericPoint Y)
    (hfx : f x = s) :
    CommRingCat.ofHom (functionFieldMap f) ≫ (genIso X x hx).hom =
      (genIso Y s hs).hom ≫ ((Scheme.residueFieldCongr hfx).inv ≫ f.residueFieldMap x) := by
  subst hx hs
  simp [genIso, functionFieldMap]
  rw [← Category.assoc (Y.residue _), Scheme.residue_residueFieldCongr, Category.assoc,
    Scheme.residue_residueFieldMap]
  simp [TopCat.Presheaf.stalkCongr_hom]

private lemma genIso_comp_apply {V P W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (u : V ⟶ P) (g : P ⟶ W) [IsDominant (u ≫ g)] (hx : g (u (genericPoint V)) = genericPoint W)
    (a : W.functionField) :
    (genIso V (genericPoint V) rfl).hom (functionFieldMap (u ≫ g) a) =
      u.residueFieldMap (genericPoint V) (g.residueFieldMap (u (genericPoint V))
        ((genIso W (g (u (genericPoint V))) hx).hom a)) := by
  have := ConcreteCategory.congr_hom
    (genIso_square (u ≫ g) (genericPoint V) rfl (g (u (genericPoint V))) hx rfl) a
  have e1 : ∀ (h : (u ≫ g) (genericPoint V) = g (u (genericPoint V))),
      (Scheme.residueFieldCongr h).inv = 𝟙 _ := fun h => rfl
  simp only [CommRingCat.comp_apply, e1, CommRingCat.id_apply, Scheme.residueFieldMap_comp,
    CommRingCat.hom_ofHom] at this
  exact this

private lemma ofPointTensor_inl {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} (t : ↥(pullback f g))
    (b : X.residueField (Scheme.Pullback.Triplet.ofPoint t).x) :
    Scheme.Pullback.ofPointTensor t ((Scheme.Pullback.Triplet.ofPoint t).tensorInl b) =
      (pullback.fst f g).residueFieldMap t b := by
  have : (Scheme.Pullback.Triplet.ofPoint t).tensorInl ≫ Scheme.Pullback.ofPointTensor t =
      (pullback.fst f g).residueFieldMap t := pushout.inl_desc _ _ _
  exact ConcreteCategory.congr_hom this b

private lemma ofPointTensor_inr {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} (t : ↥(pullback f g))
    (b : Y.residueField (Scheme.Pullback.Triplet.ofPoint t).y) :
    Scheme.Pullback.ofPointTensor t ((Scheme.Pullback.Triplet.ofPoint t).tensorInr b) =
      (pullback.snd f g).residueFieldMap t b := by
  have : (Scheme.Pullback.Triplet.ofPoint t).tensorInr ≫ Scheme.Pullback.ofPointTensor t =
      (pullback.snd f g).residueFieldMap t := pushout.inr_desc _ _ _
  exact ConcreteCategory.congr_hom this b

private lemma tensor_artinian_reduced (F E E' : Type u) [Field F] [Field E] [Field E']
    [Algebra F E] [Algebra F E'] [PerfectField F] [Module.Finite F E'] :
    IsArtinianRing (E ⊗[F] E') ∧ IsReduced (E ⊗[F] E') := by
  haveI : Algebra.IsSeparable F E' := inferInstance
  haveI : Algebra.FormallyUnramified F E' := Algebra.FormallyUnramified.of_isSeparable F E'
  haveI : Algebra.FormallyUnramified E (E ⊗[F] E') := inferInstance
  haveI : Module.Finite E (E ⊗[F] E') := inferInstance
  haveI : Algebra.EssFiniteType E (E ⊗[F] E') := inferInstance
  exact ⟨IsArtinianRing.of_finite E _, Algebra.FormallyUnramified.isReduced_of_field E _⟩

private lemma surjective_of_comp_spec_eq {P : Scheme.{u}} (p : P) {K : Type u} [Field K]
    (ε : Spec (.of K) ⟶ P) (hε : ε (IsLocalRing.closedPoint K) = p)
    (φ : CommRingCat.of K ⟶ P.residueField p) (hφ : Spec.map φ ≫ ε = P.fromSpecResidueField p) :
    Function.Surjective φ := by
  subst hε
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Spec (.of K) ⟶ Spec (P.residueField (ε (IsLocalRing.closedPoint K))),
      ε = ρ ≫ P.fromSpecResidueField _ :=
    ⟨_, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K P ε).symm⟩
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective ρ
  have h : Spec.map φ ≫ Spec.map ψ ≫ P.fromSpecResidueField _ = 𝟙 _ ≫ P.fromSpecResidueField _ := by
    rw [Category.id_comp]; exact (congrArg (Spec.map φ ≫ ·) hρ.symm).trans hφ
  have h1 : Spec.map φ ≫ Spec.map ψ = 𝟙 _ := by
    rw [← Category.assoc] at h
    exact (cancel_mono (P.fromSpecResidueField _)).1 h
  have h2 : ψ ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, h1, Spec.map_id]
  intro y
  exact ⟨ψ y, by simpa using ConcreteCategory.congr_hom h2 y⟩

private lemma residueFieldMap_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : Function.Surjective (Scheme.Hom.stalkMap f x)) :
    Function.Surjective (f.residueFieldMap x) := by
  intro y
  obtain ⟨s, hs⟩ := X.residue_surjective x y
  obtain ⟨t, rfl⟩ := h s
  refine ⟨Y.residue (f x) t, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) t
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
  rw [this, hs]

private theorem core {X Y Y' X' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Y']
    [IsIntegral X'] {f : X ⟶ Y} {α : Y' ⟶ Y} [IsDominant f] [IsDominant α] {Z : Scheme.{u}}
    [IrreducibleSpace Z] (ι : Z ⟶ pullback f α) [IsClosedImmersion ι]
    (u : X' ⟶ pullback f α) [IsDominant (u ≫ pullback.fst f α)] [PerfectField Y.functionField]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    (H1 : ∀ t : ↥(pullback f α), pullback.snd f α t = genericPoint Y' → t ∈ Set.range ι)
    (H2 : u (genericPoint X') = ι (genericPoint Z))
    (H3 : Function.Surjective (u.residueFieldMap (genericPoint X'))) :
    ∃ _ : IsDominant (u ≫ pullback.snd f α),
      letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* X'.functionField,
        ∀ (a : X.functionField) (c : Y'.functionField),
          e (a ⊗ₜ c) = functionFieldMap (u ≫ pullback.fst f α) a *
            functionFieldMap (u ≫ pullback.snd f α) c := by
  classical
  set p : ↥(pullback f α) := u (genericPoint X') with hp
  have hsnd : pullback.snd f α p = genericPoint Y' := by
    rw [H2]; exact snd_apply_eq_generic ι H1
  have hfst : pullback.fst f α p = genericPoint X :=
    apply_genericPoint_eq_genericPoint (u ≫ pullback.fst f α)
  have hdom : IsDominant (u ≫ pullback.snd f α) :=
    isDominant_of_apply_generic _ (by rw [Scheme.Hom.comp_apply, ← hp]; exact hsnd)
  refine ⟨hdom, ?_⟩
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra α
  haveI := hα
  let T := Scheme.Pullback.Triplet.ofPoint p
  have hx : T.x = genericPoint X := hfst
  have hy : T.y = genericPoint Y' := hsnd
  have hs : T.s = genericPoint Y := by
    show f (pullback.fst f α p) = _
    rw [hfst]; exact apply_genericPoint_eq_genericPoint f
  obtain ⟨θ, hθl, hθr⟩ : ∃ θ : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* T.tensor,
      (∀ a : X.functionField, θ (a ⊗ₜ 1) = T.tensorInl ((genIso X T.x hx).hom a)) ∧
      (∀ c : Y'.functionField, θ (1 ⊗ₜ c) = T.tensorInr ((genIso Y' T.y hy).hom c)) :=
    exists_tensor_equiv_pushout (F := Y.functionField)
    (E := X.functionField) (E' := Y'.functionField)
    ((Scheme.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
    ((Scheme.residueFieldCongr T.hy).inv ≫ α.residueFieldMap T.y) (genIso Y T.s hs)
    (genIso X T.x hx) (genIso Y' T.y hy) (genIso_square f T.x hx T.s hs T.hx)
    (genIso_square α T.y hy T.s hs T.hy)
  obtain ⟨hArt, hRed⟩ := tensor_artinian_reduced Y.functionField X.functionField Y'.functionField
  haveI : IsArtinianRing T.tensor := θ.isArtinianRing
  haveI : IsReduced T.tensor := isReduced_of_injective θ.symm.toRingHom θ.symm.injective
  haveI := isPreimmersion_specTensorTo T
  have hfield : IsField T.tensor :=
    isField_of_fibre (R := T.tensor) ι T.SpecTensorTo
      (fun q => H1 _ (by rw [Scheme.Pullback.Triplet.snd_SpecTensorTo_apply]; exact hy))
      (Scheme.Pullback.SpecOfPoint p)
      ((Scheme.Pullback.SpecTensorTo_SpecOfPoint p).trans H2)
  letI : Field T.tensor := hfield.toField
  have hsurj : Function.Surjective (Scheme.Pullback.ofPointTensor p) := by
    refine surjective_of_comp_spec_eq (K := T.tensor) p T.SpecTensorTo ?_
      (Scheme.Pullback.ofPointTensor p) (Scheme.Pullback.ofPointTensor_SpecTensorTo p)
    have : IsLocalRing.closedPoint T.tensor = Scheme.Pullback.SpecOfPoint p :=
      Subsingleton.elim _ _
    exact (congrArg T.SpecTensorTo this).trans (Scheme.Pullback.SpecTensorTo_SpecOfPoint p)
  let Φ : T.tensor ⟶ X'.residueField (genericPoint X') :=
    Scheme.Pullback.ofPointTensor p ≫ u.residueFieldMap (genericPoint X')
  have hΦsurj : Function.Surjective Φ :=
    H3.comp hsurj
  have hΦinj : Function.Injective Φ := (RingHom.injective Φ.hom)
  let eΦ : T.tensor ≃+* X'.residueField (genericPoint X') :=
    RingEquiv.ofBijective Φ.hom ⟨hΦinj, hΦsurj⟩
  let eK : X'.functionField ≃+* X'.residueField (genericPoint X') :=
    (genIso X' (genericPoint X') rfl).commRingCatIsoToRingEquiv
  have hu1 : ∀ a : X.functionField,
      eK (functionFieldMap (u ≫ pullback.fst f α) a) = eΦ (θ (a ⊗ₜ 1)) := by
    intro a
    rw [hθl a]
    refine (genIso_comp_apply u (pullback.fst f α) hfst a).trans ?_
    exact congrArg (u.residueFieldMap (genericPoint X')) (ofPointTensor_inl p _).symm
  have hu2 : ∀ c : Y'.functionField,
      eK (functionFieldMap (u ≫ pullback.snd f α) c) = eΦ (θ (1 ⊗ₜ c)) := by
    intro c
    rw [hθr c]
    refine (genIso_comp_apply u (pullback.snd f α) hsnd c).trans ?_
    exact congrArg (u.residueFieldMap (genericPoint X')) (ofPointTensor_inr p _).symm
  refine ⟨θ.trans (eΦ.trans eK.symm), fun a c => ?_⟩
  apply eK.injective
  simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, map_mul]
  rw [hu1 a, hu2 c, ← map_mul, ← map_mul]
  congr 2
  simp

private lemma normalization_generic {K : Type u} [Field K] {V : Scheme.{u}} (j : Spec (.of K) ⟶ V)
    [QuasiCompact j] [QuasiSeparated j] [IsPreimmersion j] [IrreducibleSpace j.normalization]
    (z : V) (hz : ∃ ν, j ν = z) (n : j.normalization) (hn : n = genericPoint _) :
    j.fromNormalization n = z ∧ Function.Surjective (j.fromNormalization.residueFieldMap n) := by
  obtain ⟨ν, hν⟩ := hz
  have h1 : j.toNormalization ν = n := by
    have hrange : Set.range j.toNormalization = {j.toNormalization ν} := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact congrArg j.toNormalization (Subsingleton.elim q ν)
      · rintro rfl; exact ⟨ν, rfl⟩
    have hd : IsGenericPoint (j.toNormalization ν) (Set.univ : Set _) := by
      rw [isGenericPoint_def]
      have := (IsDominant.denseRange (f := j.toNormalization)).closure_range
      rwa [hrange] at this
    rw [hn]
    exact hd.eq (genericPoint_spec _)
  have h2 : j.fromNormalization (j.toNormalization ν) = z := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact hν
  subst h1
  refine ⟨h2, ?_⟩
  have hjt : j.toNormalization ≫ j.fromNormalization = j :=
    Scheme.Hom.toNormalization_fromNormalization j
  have hjs : Function.Surjective (j.residueFieldMap ν) :=
    residueFieldMap_surjective j ν (IsPreimmersion.toSurjectiveOnStalks.stalkMap_surjective ν)
  have hcomp := Scheme.residueFieldMap_comp j.toNormalization j.fromNormalization ν
  have hcong := Scheme.Hom.residueFieldMap_congr hjt ν
  have hcc := hcong.symm.trans hcomp
  have hsj : ∀ w, ∃ x, j.toNormalization.residueFieldMap ν
      (j.fromNormalization.residueFieldMap (j.toNormalization ν) x) = w := by
    intro w
    obtain ⟨x'', hx''⟩ := hjs w
    have h : (j.toNormalization ≫ j.fromNormalization) ν = j ν := by rw [hjt]
    refine ⟨(Scheme.residueFieldCongr h).inv x'', ?_⟩
    have := ConcreteCategory.congr_hom hcc ((Scheme.residueFieldCongr h).inv x'')
    have e2 : (Scheme.residueFieldCongr h).hom ((Scheme.residueFieldCongr h).inv x'') = x'' := by
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
    refine this.symm.trans ?_
    show j.residueFieldMap ν ((Scheme.residueFieldCongr h).hom ((Scheme.residueFieldCongr h).inv x'')) = w
    rw [e2]; exact hx''
  have hinj : Function.Injective (j.toNormalization.residueFieldMap ν) :=
    RingHom.injective ((j.toNormalization.residueFieldMap ν).hom)
  intro y
  obtain ⟨x, hx⟩ := hsj (j.toNormalization.residueFieldMap ν y)
  exact ⟨x, hinj hx⟩

private theorem main_aux {X Y Y' X' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Y']
    [IsIntegral X'] {f : X ⟶ Y} {α : Y' ⟶ Y} [IsDominant f] [IsDominant α]
    [PerfectField Y.functionField]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    (Z : (pullback f α).IdealSheafData) [IsIntegral Z.subscheme]
    (e : X' ≅ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization)
    {νX : X' ⟶ X} [IsDominant νX] {f' : X' ⟶ Y'}
    (hν : νX = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.fst f α)
    (hf' : f' = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.snd f α)
    (hrange : ∀ t : ↥(pullback f α), pullback.snd f α t = genericPoint Y' →
      t ∈ Set.range Z.subschemeι) :
    ∃ _ : IsDominant f',
      letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* X'.functionField,
        ∀ (a : X.functionField) (c : Y'.functionField),
          e (a ⊗ₜ c) = functionFieldMap νX a * functionFieldMap f' c := by
  haveI : IsIntegral (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization :=
    isIntegral_of_isOpenImmersion e.inv
  have hν' : νX = (e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
      ≫ Z.subschemeι) ≫ pullback.fst f α := by rw [hν]; simp only [Category.assoc]
  have hf'' : f' = (e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
      ≫ Z.subschemeι) ≫ pullback.snd f α := by rw [hf']; simp only [Category.assoc]
  subst hν' hf''
  letI : Field (Z.subscheme.presheaf.stalk (genericPoint Z.subscheme)) :=
    inferInstanceAs (Field Z.subscheme.functionField)
  have hn := genericPoint_eq_of_isOpenImmersion e.hom
  obtain ⟨hπ, hsurjπ⟩ := normalization_generic
    (K := Z.subscheme.presheaf.stalk (genericPoint Z.subscheme))
    (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)) (genericPoint Z.subscheme)
    ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩ (e.hom (genericPoint X')) hn
  refine core Z.subschemeι (e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
      ≫ Z.subschemeι) hα hrange ?_ ?_
  · show Z.subschemeι ((Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
      (e.hom (genericPoint X'))) = _
    rw [hπ]
  · have s1 : Function.Surjective (Z.subschemeι.residueFieldMap
        ((Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
          (e.hom (genericPoint X')))) :=
      residueFieldMap_surjective _ _ (IsPreimmersion.toSurjectiveOnStalks.stalkMap_surjective _)
    have s3 : Function.Surjective (e.hom.residueFieldMap (genericPoint X')) :=
      (ConcreteCategory.bijective_of_isIso _).2
    have c1 := Scheme.residueFieldMap_comp e.hom
      ((Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫ Z.subschemeι)
      (genericPoint X')
    have c2 := Scheme.residueFieldMap_comp
      (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization Z.subschemeι
      (e.hom (genericPoint X'))
    intro y
    obtain ⟨y2, hy2⟩ := s3 y
    obtain ⟨y1, hy1⟩ := hsurjπ y2
    obtain ⟨y0, hy0⟩ := s1 y1
    refine ⟨y0, ?_⟩
    have h1 := ConcreteCategory.congr_hom c1 y0
    have h2 := ConcreteCategory.congr_hom c2 y0
    refine h1.trans ?_
    show (e.hom.residueFieldMap (genericPoint X'))
      (((Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
        Z.subschemeι).residueFieldMap (e.hom (genericPoint X')) y0) = y
    rw [h2]
    show (e.hom.residueFieldMap (genericPoint X'))
      ((Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization.residueFieldMap
        (e.hom (genericPoint X')) (Z.subschemeι.residueFieldMap _ y0)) = y
    rw [hy0, hy1, hy2]

/-- **The function field of an induced fibration.** Let `f : X ⟶ Y` be a contraction of normal
varieties over a field of characteristic zero and `α : Y' ⟶ Y` a dominant, generically finite
morphism. If `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X`, is the fibration induced by `α`, then
`f'` is dominant and `a ⊗ c ↦ ν_X^* a · f'^* c` is a ring isomorphism
`k(X) ⊗_{k(Y)} k(Y') ≃ k(X')`. -/
@[mmp "lem_cbf_induced_fibration_function_field"]
public theorem IsInducedFibration.exists_ringEquiv_tensorProduct_functionField {k : Type u}
    [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y Y' : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y} {α : Y' ⟶ Y}
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    {f' : X' ⟶ Y'} {B' : RDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    (hf : IsContraction k sY sX f) [IsDominant f] [IsDominant α]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField) :
    ∃ _ : IsDominant f',
      letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* X'.functionField,
        ∀ (a : X.functionField) (c : Y'.functionField),
          e (a ⊗ₜ c) = functionFieldMap νX a * functionFieldMap f' c := by
  classical
  unfold IsInducedFibration at h
  obtain ⟨hZ, e, hν, hf', -⟩ := h
  haveI := hZ
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  refine main_aux hα _ e hν hf' ?_
  intro t ht
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine subset_closure ?_
  rw [Scheme.Pullback.range_map]
  exact ⟨⟨pullback.fst f α t, by simp⟩, ⟨IsLocalRing.closedPoint _,
    Scheme.fromSpecStalk_closedPoint.trans ht.symm⟩⟩

end MMP.Flips
