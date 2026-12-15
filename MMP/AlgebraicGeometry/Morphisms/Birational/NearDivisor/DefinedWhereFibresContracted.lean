module
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus

/-!
# A rational map is defined where a resolution contracts the fibres

Let `χ : Y₁ ⤏ Y₂` be a rational map of varieties over a field `k`, with `Y₁` normal and `Y₂`
proper, and let `(W, p, q)` be a common resolution of `χ`. If `O ⊆ Y₁` is an open subset such
that `q(p⁻¹(x))` is a single point for every closed point `x ∈ O`, then `χ` is defined on `O`.

Let `Γ ⊆ Y₁ × Y₂` be the image of `(p, q) : W ⟶ Y₁ × Y₂`. Its first projection `r : Γ ⟶ Y₁` is a
proper birational morphism whose fibres over the closed points of `O` are finite, since they lie in
the fibre of `Y₁ × Y₂` over a pair of closed points. As `Y₁` is normal, `r` is an isomorphism over
the open set of points with finite fibre, which contains `O` because `Y₁` is a Jacobson space; the
second projection composed with `r⁻¹` represents `χ` on `O`.

## Main results

* `IsCommonResolution.le_dom_of_image_preimage_eq_singleton`: `χ` is defined on `O`.

## Implementation notes

That `χ` is defined on `O` is `O ≤ RationalMap.dom χ`: every point of `O` lies in the domain of
some representative of `χ`. Since `Y₁` is reduced and `Y₂` separated, `χ` then has a representative
(`AlgebraicGeometry.Scheme.RationalMap.toPartialMap`) whose domain contains `O`.

[BCHM, §5] works with a birational map of normal projective varieties over `ℂ`. Here `χ` need not
be birational, `Y₂` need not be normal, `Y₁` need not be projective, and `Y₂` is only assumed
proper. The fibres of `Y₁ × Y₂` over pairs of closed points are finite over an arbitrary field
`k`, since the residue fields of closed points are finite extensions of `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.IsCommonResolution

section Helpers

open CategoryTheory.Limits

/-- Over a field, the points of a fibre product lying over two closed points form a finite set. -/
private theorem finite_pullback_fibre {k : Type u} [Field k] {A B : Scheme.{u}}
    (sA : A ⟶ Spec (.of k)) (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sA]
    [LocallyOfFiniteType sB] {x : A} {y : B} (hx : IsClosed ({x} : Set A))
    (hy : IsClosed ({y} : Set B)) :
    {t : (pullback sA sB : Scheme.{u}) | pullback.fst sA sB t = x ∧ pullback.snd sA sB t = y}.Finite := by
  have hax : IsClosedImmersion (A.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have hay : IsClosedImmersion (B.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have h1 : IsFinite (A.fromSpecResidueField x ≫ sA) := by
    have : LocallyOfFiniteType (A.fromSpecResidueField x ≫ sA) := inferInstance
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    exact this
  have h2 : (Set.univ : Set (pullback (A.fromSpecResidueField x ≫ sA)
      (B.fromSpecResidueField y ≫ sB) : Scheme.{u})).Finite := by
    have : IsFinite (pullback.snd (A.fromSpecResidueField x ≫ sA)
      (B.fromSpecResidueField y ≫ sB)) := inferInstance
    have := (pullback.snd (A.fromSpecResidueField x ≫ sA)
      (B.fromSpecResidueField y ≫ sB)).finite_preimage_singleton default
    convert this using 1
    ext t
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
    exact Subsingleton.elim _ _
  have h3 := Scheme.Pullback.range_map (A.fromSpecResidueField x ≫ sA)
    (B.fromSpecResidueField y ≫ sB) sA sB (A.fromSpecResidueField x)
    (B.fromSpecResidueField y) (𝟙 _) (by simp) (by simp)
  refine (h2.image (pullback.map (A.fromSpecResidueField x ≫ sA)
    (B.fromSpecResidueField y ≫ sB) sA sB (A.fromSpecResidueField x)
    (B.fromSpecResidueField y) (𝟙 _) (by simp) (by simp))).subset ?_
  intro t ht
  have : t ∈ Set.range (pullback.map (A.fromSpecResidueField x ≫ sA)
      (B.fromSpecResidueField y ≫ sB) sA sB (A.fromSpecResidueField x)
      (B.fromSpecResidueField y) (𝟙 _) (by simp) (by simp)) := by
    rw [h3]
    exact ⟨⟨default, by simp [ht.1]⟩, ⟨default, by simp [ht.2]⟩⟩
  obtain ⟨z, rfl⟩ := this
  exact ⟨z, trivial, rfl⟩

/-- A morphism of integral schemes is birational if and only if it maps the generic point to the
generic point and induces an isomorphism on the stalks there. -/
private theorem isBirational_iff_of_isIntegral' {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) : AlgebraicGeometry.IsBirational f ↔
      f (genericPoint X) = genericPoint Y ∧ IsIso (f.stalkMap (genericPoint X)) := by
  unfold AlgebraicGeometry.IsBirational
  rw [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton]
  simp

/-- If `γ ≫ r` is birational and `γ` is dominant, then `r` is birational. -/
private theorem isBirational_of_comp_of_dominant {W Γ Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Γ] [IsIntegral Y] (γ : W ⟶ Γ) [IsDominant γ] (r : Γ ⟶ Y)
    (h : AlgebraicGeometry.IsBirational (γ ≫ r)) : AlgebraicGeometry.IsBirational r := by
  rw [isBirational_iff_of_isIntegral'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hγ : γ (genericPoint W) = genericPoint Γ := map_genericPoint_of_isDominant γ
  refine ⟨by rw [← hγ, ← Scheme.Hom.comp_apply, h1], ?_⟩
  rw [← hγ]
  rw [Scheme.Hom.stalkMap_comp] at h2
  have hfield : IsField (Γ.presheaf.stalk (γ (genericPoint W))) := by
    refine isField_stalk_of_closure_mem_irreducibleComponents Γ _ ?_
    rw [hγ, (genericPoint_spec Γ).def, irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  have hinj : Function.Injective (γ.stalkMap (genericPoint W)).hom := by
    letI := hfield.toField
    exact RingHom.injective _
  have hsurj : Function.Surjective (γ.stalkMap (genericPoint W)).hom :=
    Function.Surjective.of_comp ((ConcreteCategory.isIso_iff_bijective _).mp h2).2
  have : IsIso (γ.stalkMap (genericPoint W)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this h2

/-- The graph of a morphism `W ⟶ Y₁ ×ₖ Y₂`: the scheme-theoretic image `Γ` of `(p, q)`, with its
two projections. -/
private theorem exists_graph {k : Type u} [Field k] {Y₁ Y₂ W : Scheme.{u}}
    {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    (hY₁ : AlgebraicGeometry.IsVariety k s₁) (hY₂ : AlgebraicGeometry.IsProperVariety k s₂)
    [IsIntegral W] (p : W ⟶ Y₁) (q : W ⟶ Y₂) [IsProper p] [IsProper q]
    (hcomm : q ≫ s₂ = p ≫ s₁) (hbp : AlgebraicGeometry.IsBirational p) :
    ∃ (Γ : Scheme.{u}) (_ : IsIntegral Γ) (γ : W ⟶ Γ) (r : Γ ⟶ Y₁) (t : Γ ⟶ Y₂),
      γ ≫ r = p ∧ γ ≫ t = q ∧ IsProper r ∧ AlgebraicGeometry.IsBirational r ∧
      ∀ x : Y₁, IsClosed ({x} : Set Y₁) → (∃ y : Y₂, q '' (p ⁻¹' {x}) = {y}) →
        (r ⁻¹' {x}).Finite := by
  haveI := hY₁
  haveI := hY₂
  haveI : IsProper s₂ := hY₂.toIsProper
  let f : W ⟶ pullback s₁ s₂ := pullback.lift p q hcomm.symm
  have hfp : f ≫ pullback.fst s₁ s₂ = p := pullback.lift_fst _ _ _
  have hfq : f ≫ pullback.snd s₁ s₂ = q := pullback.lift_snd _ _ _
  haveI : IsProper f := by
    have : IsProper (f ≫ pullback.fst s₁ s₂) := by rw [hfp]; infer_instance
    exact IsProper.of_comp f (pullback.fst s₁ s₂)
  haveI : IsReduced W := inferInstance
  haveI : IsReduced f.image := by
    have h := Scheme.Hom.ker_eq_vanishingIdeal_closure_range f
    change IsReduced f.ker.subscheme
    rw [h]
    infer_instance
  haveI : Surjective f.toImage := inferInstance
  haveI : IsDominant f.toImage := inferInstance
  haveI : IrreducibleSpace f.image :=
    Function.Surjective.irreducibleSpace f.toImage.continuous Surjective.surj
  haveI : IsIntegral f.image := isIntegral_of_irreducibleSpace_of_isReduced _
  have hγr : f.toImage ≫ f.imageι ≫ pullback.fst s₁ s₂ = p := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hfp]
  refine ⟨f.image, inferInstance, f.toImage, f.imageι ≫ pullback.fst s₁ s₂,
    f.imageι ≫ pullback.snd s₁ s₂, hγr, ?_, inferInstance,
    isBirational_of_comp_of_dominant f.toImage _ (hγr ▸ hbp), ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, hfq]
  · rintro x hx ⟨y, hy⟩
    have hyc : IsClosed ({y} : Set Y₂) := by
      rw [← hy]
      exact q.isClosedMap _ (hx.preimage p.continuous)
    have hS := finite_pullback_fibre s₁ s₂ hx hyc
    refine (Set.Finite.preimage (f := f.imageι) f.imageι.isEmbedding.injective.injOn hS).subset ?_
    intro z hz
    obtain ⟨w, rfl⟩ := (Surjective.surj (f := f.toImage)) z
    have e1 : f.imageι (f.toImage w) = f w := by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    have hz' : p w = x := by
      have : (f.toImage ≫ f.imageι ≫ pullback.fst s₁ s₂) w = x := hz
      rwa [hγr] at this
    have hqw : q w = y := by
      have : q w ∈ q '' (p ⁻¹' {x}) := ⟨w, hz', rfl⟩
      rw [hy] at this
      exact this
    refine ⟨?_, ?_⟩
    · change pullback.fst s₁ s₂ (f.imageι (f.toImage w)) = x
      rw [e1, ← Scheme.Hom.comp_apply, hfp, hz']
    · change pullback.snd s₁ s₂ (f.imageι (f.toImage w)) = y
      rw [e1, ← Scheme.Hom.comp_apply, hfq, hqw]

/-- If `r ∣_ O` is an isomorphism, `O` carries a section of `r`, and every morphism into `Γ`
lying over `O` factors through it. -/
private theorem exists_section {Γ Y : Scheme.{u}} (r : Γ ⟶ Y) (O : Y.Opens) [IsIso (r ∣_ O)] :
    ∃ s : (O : Scheme.{u}) ⟶ Γ, ∀ {T : Scheme.{u}} (c : T ⟶ Γ) (d : T ⟶ (O : Scheme.{u})),
      c ≫ r = d ≫ O.ι → c = d ≫ s := by
  refine ⟨inv (r ∣_ O) ≫ (r ⁻¹ᵁ O).ι, fun {T} c d h => ?_⟩
  have pb := isPullback_morphismRestrict r O
  obtain ⟨l, hl1, hl2⟩ : ∃ l : T ⟶ (r ⁻¹ᵁ O : Scheme.{u}),
      l ≫ (r ⁻¹ᵁ O).ι = c ∧ l ≫ (r ∣_ O) = d :=
    ⟨pb.lift d c h.symm, pb.lift_snd d c h.symm, pb.lift_fst d c h.symm⟩
  subst hl1 hl2
  simp

/-- A proper birational morphism `r : Γ ⟶ Y₁` of integral schemes with `Y₁` normal and of finite
type over a field is an isomorphism over every open set `O` all of whose closed points have finite
fibre. -/
private theorem isIso_morphismRestrict_of_finite_fibres {k : Type u} [Field k]
    {Γ Y₁ : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (.of k)} [LocallyOfFiniteType s₁] [IsIntegral Γ]
    [IsIntegral Y₁] [IsNormal Y₁] (r : Γ ⟶ Y₁) [IsProper r]
    (hr : AlgebraicGeometry.IsBirational r) (O : Y₁.Opens)
    (hfin : ∀ x : Y₁, IsClosed ({x} : Set Y₁) → x ∈ O → (r ⁻¹' {x}).Finite) :
    IsIso (r ∣_ O) := by
  obtain ⟨hU, hiso⟩ := ((MMP.Resolution.Bridges.isOpen_finiteFibreLocus_and_isIso r hr).1
    inferInstance)
  set Of : Y₁.Opens := ⟨MMP.Resolution.Bridges.finiteFibreLocus r, hU⟩ with hOf
  haveI : JacobsonSpace Y₁ := LocallyOfFiniteType.jacobsonSpace s₁
  have hsub : O ≤ Of := by
    intro z hz
    by_contra hzn
    have hne : ((Of : Set Y₁)ᶜ ∩ (O : Set Y₁)).Nonempty := ⟨z, hzn, hz⟩
    have hlc : IsLocallyClosed ((Of : Set Y₁)ᶜ ∩ (O : Set Y₁)) :=
      (Of.isOpen.isClosed_compl.isLocallyClosed).inter O.isOpen.isLocallyClosed
    obtain ⟨c, ⟨hcn, hcO⟩, hcc⟩ := nonempty_inter_closedPoints hne hlc
    exact hcn (hfin c hcc hcO)
  have h1 : MMP.Mori.IsBiregular r Of := hiso
  have h2 := MMP.Mori.isBiregular_iff_le_biregularLocus.mp h1
  exact MMP.Mori.isBiregular_iff_le_biregularLocus.mpr (hsub.trans h2)

end Helpers

/-- **A rational map is defined where a resolution contracts the fibres.** Let `χ : Y₁ ⤏ Y₂` be
a rational map of varieties over `k` with `Y₁` normal and `Y₂` proper, `(W, p, q)` a common
resolution of `χ`, and `O ⊆ Y₁` an open subset such that `q(p⁻¹(x))` is a single point for every
closed point `x ∈ O`. Then `χ` is defined on `O`. -/
@[mmp "lem_bsl_morphism_near_divisor_graph"]
public theorem le_dom_of_image_preimage_eq_singleton {k : Type u} [Field k]
    {Y₁ Y₂ W : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    (hY₁ : IsNormalVariety k s₁) (hY₂ : IsProperVariety k s₂)
    {χ : RationalMap Y₁ Y₂} {p : W ⟶ Y₁} {q : W ⟶ Y₂}
    (hW : IsCommonResolution s₁ s₂ χ p q) (O : Y₁.Opens)
    (hO : ∀ x : Y₁, IsClosed ({x} : Set Y₁) → x ∈ O → ∃ y : Y₂, q '' (p ⁻¹' {x}) = {y}) :
    O ≤ RationalMap.dom χ := by
  intro x hxO
  obtain ⟨hv₁, hN₁⟩ := hY₁
  haveI := hv₁
  haveI : IsNormal Y₁ := hN₁
  obtain ⟨hvW, -⟩ := hW.isNormalVariety
  haveI : IsIntegral W := hvW.toIsIntegral
  haveI : IsProper p := hW.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hW.isGrothendieckProjective_snd.isProper
  haveI : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian s₁
  have hbp : AlgebraicGeometry.IsBirational p :=
    MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hW.isBirationalMorphism_fst
  obtain ⟨Γ, hΓ, γ, r, t, hγr, hγt, hrp, hrb, hfin⟩ :=
    exists_graph hv₁ hY₂ p q hW.comp_eq_comp hbp
  haveI := hrp
  haveI : IsIso (r ∣_ O) := isIso_morphismRestrict_of_finite_fibres (s₁ := s₁) r hrb O
    fun x hx hxO => hfin x hx (hO x hx hxO)
  obtain ⟨s, hs⟩ := exists_section r O
  obtain ⟨hU, hiso⟩ := (MMP.Resolution.Bridges.isOpen_finiteFibreLocus_and_isIso p hbp).1
    inferInstance
  set F : Y₁.Opens := ⟨MMP.Resolution.Bridges.finiteFibreLocus p, hU⟩ with hF
  haveI : IsIso (p ∣_ F) := hiso
  have hηF : p (genericPoint W) ∈ F := MMP.Mori.map_genericPoint_mem_finiteFibreLocus p hbp
  have hdF : Dense (F : Set Y₁) := F.isOpen.dense ⟨_, hηF⟩
  have hdW : Dense ((p ⁻¹ᵁ F : W.Opens) : Set W) :=
    (p ⁻¹ᵁ F).isOpen.dense ⟨genericPoint W, hηF⟩
  let e' : W.PartialIso Y₁ :=
    { source := p ⁻¹ᵁ F, dense_source := hdW, target := F, dense_target := hdF,
      iso := asIso (p ∣_ F) }
  have he' : e'.toRationalMap = p.toRationalMap := by
    refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨p ⁻¹ᵁ F, hdW, le_rfl, le_top, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialIso.toPartialMap, e',
      Scheme.Hom.toPartialMap_hom, asIso_hom]
    change W.homOfLE _ ≫ p ∣_ F ≫ F.ι = W.homOfLE _ ≫ W.topIso.hom ≫ p
    rw [morphismRestrict_ι]
    simp
  obtain ⟨h, hinv, hq⟩ := hW.exists_isInverse_compHom
  have hh : h = e'.symm.toRationalMap :=
    (MMP.Positivity.IsBirational.existsUnique_isInverse hW.isBirationalMorphism_fst).unique
      hinv ⟨e', he', rfl⟩
  have hdO : Dense (O : Set Y₁) := O.isOpen.dense ⟨x, hxO⟩
  have hne : ((O : Set Y₁) ∩ (F : Set Y₁)).Nonempty :=
    hdF.inter_open_nonempty (O : Set Y₁) O.isOpen ⟨x, hxO⟩
  have hdU : Dense ((O ⊓ F : Y₁.Opens) : Set Y₁) := (O ⊓ F).isOpen.dense hne
  refine Scheme.RationalMap.mem_domain.mpr ⟨⟨O, hdO, s ≫ t⟩, hxO, ?_⟩
  rw [← hq, hh]
  change _ = (e'.symm.toPartialMap.compHom q).toRationalMap
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ⟨O ⊓ F, hdU, inf_le_left, inf_le_right, ?_⟩
  set a : ((O ⊓ F : Y₁.Opens) : Scheme.{u}) ⟶ W :=
    Y₁.homOfLE (inf_le_right : O ⊓ F ≤ F) ≫ inv (p ∣_ F) ≫ (p ⁻¹ᵁ F).ι with ha_def
  have ha : a ≫ p = (O ⊓ F).ι := by
    rw [ha_def, Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.homOfLE_ι]
  have hc : a ≫ γ = Y₁.homOfLE (inf_le_left : O ⊓ F ≤ O) ≫ s :=
    hs (a ≫ γ) (Y₁.homOfLE inf_le_left) (by rw [Category.assoc, hγr, ha, Scheme.homOfLE_ι])
  change Y₁.homOfLE (inf_le_left : O ⊓ F ≤ O) ≫ s ≫ t = Y₁.homOfLE (inf_le_right : O ⊓ F ≤ F) ≫
    ((asIso (p ∣_ F)).symm.hom ≫ (p ⁻¹ᵁ F).ι) ≫ q
  rw [← Category.assoc, ← hc, Category.assoc, hγt, ha_def]
  simp

end MMP.Mori.IsCommonResolution
