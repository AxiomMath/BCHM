module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.MainComponent
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftDominant
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# The normalized blow-up of a pulled-back ideal and the main component

Let `f : X ⟶ B` be a dominant morphism of normal varieties over a field `k`, let `I ≠ 0` be an
ideal sheaf on `B` with centre `Z = V(I)`, let `π_B : B_I ⟶ B` be its normalized blow-up and
`π_X : X' ⟶ X` the normalized blow-up of the inverse image ideal `f⁻¹I · 𝒪_X`, and let
`f' : X' ⟶ B_I` be the lift of `f`, so that `f' ≫ π_B = π_X ≫ f`. Since `π_B` is an
isomorphism over `B ∖ Z`, the main component `Y` of `X ×_B B_I` with respect to `Z` is defined.
Then the morphism `(π_X, f') : X' ⟶ X ×_B B_I` factors as an isomorphism `X' ≅ Yᵛ` onto the
normalization of `Y`, followed by the normalization `Yᵛ ⟶ Y` and the inclusion
`Y ⊆ X ×_B B_I`.

## Main results

* `exists_iso_normalization_mainComponent_normalizedBlowUp`: the factorization
  `(π_X, f') = (X' ≅ Yᵛ) ≫ ν ≫ ι_Y`.

## Implementation notes

The normalized blow-ups are `normalizedBlowUp`, with the finiteness conditions `hI` and `hJ` on
the blow-ups under which they are formed; the inverse image ideal is `I.comap f`. The lift `f'`
is any morphism with `f' ≫ π_B = π_X ≫ f`; such a morphism exists and is unique by
`existsUnique_lift_normalizedBlowUp_comap`. The centre `Z` is `I.support`, and the condition
`Z ≠ B` is not assumed, since it follows from `I ≠ ⊥` on the integral scheme `B`. The main
component is `(mainComponent f π_B I.support).subscheme`, with inclusion `subschemeι`; its
normalization (Stacks, Tag 035E) is formed under the finiteness condition `hY` on its
quasi-compact opens.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- If `μ` is an isomorphism over a dense open `U`, then `μ` is dominant. -/
private theorem denseRange_of_isIso_restrict_aux' {B Z : Scheme.{u}} (μ : B ⟶ Z) (U : Z.Opens)
    [IsIso (μ ∣_ U)] (hU : Dense (U : Set Z)) : DenseRange μ := by
  refine hU.mono ?_
  intro u hu
  let q : U.toScheme := ⟨u, hu⟩
  let p := inv (μ ∣_ U) q
  refine ⟨(μ ⁻¹ᵁ U).ι p, ?_⟩
  have h1 : (μ ∣_ U) p = q := by
    show (inv (μ ∣_ U) ≫ μ ∣_ U) q = q
    simp
  calc μ ((μ ⁻¹ᵁ U).ι p) = U.ι ((μ ∣_ U) p) := by
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    _ = u := by rw [h1]; rfl

/-- If `μ` is an isomorphism over `U`, then `μ` is injective on `μ ⁻¹ U`. -/
private theorem eq_of_apply_mem_aux' {B Z : Scheme.{u}} (μ : B ⟶ Z) (U : Z.Opens)
    [IsIso (μ ∣_ U)] {x y : B} (hx : μ x ∈ U) (hy : μ y ∈ U) (h : μ x = μ y) : x = y := by
  have hx' : x ∈ μ ⁻¹ᵁ U := hx
  have hy' : y ∈ μ ⁻¹ᵁ U := hy
  let p : (μ ⁻¹ᵁ U).toScheme := ⟨x, hx'⟩
  let q : (μ ⁻¹ᵁ U).toScheme := ⟨y, hy'⟩
  have e : ∀ r : (μ ⁻¹ᵁ U).toScheme, U.ι ((μ ∣_ U) r) = μ ((μ ⁻¹ᵁ U).ι r) := fun r => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have h1 : (μ ∣_ U) p = (μ ∣_ U) q := by
    apply U.ι.isOpenEmbedding.injective
    rw [e, e]
    exact h
  have inj : Function.LeftInverse (inv (μ ∣_ U)) (μ ∣_ U) := fun a => by
    show (μ ∣_ U ≫ inv (μ ∣_ U)) a = a
    simp
  have h2 : p = q := inj.injective h1
  exact congrArg (fun r : (μ ⁻¹ᵁ U).toScheme => r.1) h2

/-- Two morphisms into `B'` that agree after composing with `π` and land over `U`, where `π` is an
isomorphism over `U`, are equal. -/
private theorem eq_of_comp_eq_of_apply_mem {B' B T : Scheme.{u}} (π : B' ⟶ B) (U : B.Opens)
    [IsIso (π ∣_ U)] {b₁ b₂ : T ⟶ B'} (h : b₁ ≫ π = b₂ ≫ π) (hU : ∀ t, π (b₁ t) ∈ U) :
    b₁ = b₂ := by
  have hU₂ : ∀ t, π (b₂ t) ∈ U := fun t => by
    have : π (b₂ t) = π (b₁ t) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
    rw [this]; exact hU t
  have hlift : ∀ (b : T ⟶ B'), (∀ t, π (b t) ∈ U) → ∃ a : T ⟶ (π ⁻¹ᵁ U).toScheme,
      a ≫ (π ⁻¹ᵁ U).ι = b := fun b hb =>
    ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι b (by
      rintro _ ⟨x, rfl⟩
      simp only [Scheme.Opens.range_ι]
      exact hb x), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨a₁, ha₁⟩ := hlift b₁ hU
  obtain ⟨a₂, ha₂⟩ := hlift b₂ hU₂
  have key : a₁ ≫ (π ∣_ U) = a₂ ≫ (π ∣_ U) := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% ha₁, reassoc_of% ha₂, h]
  have ha : a₁ = a₂ := (cancel_mono (π ∣_ U)).1 key
  rw [← ha₁, ← ha₂, ha]

/-- Two morphisms into a fibre product `X ×_B B'` that agree after `fst` are equal, when they
land over `U` and `π : B' ⟶ B` is an isomorphism over `U`. -/
private theorem pullback_hom_ext_of_apply_mem {X B B' T : Scheme.{u}} (f : X ⟶ B) (π : B' ⟶ B)
    (U : B.Opens) [IsIso (π ∣_ U)] {h₁ h₂ : T ⟶ pullback f π}
    (hfst : h₁ ≫ pullback.fst f π = h₂ ≫ pullback.fst f π)
    (hU : ∀ t, f ((h₁ ≫ pullback.fst f π) t) ∈ U) : h₁ = h₂ := by
  refine pullback.hom_ext hfst ?_
  refine eq_of_comp_eq_of_apply_mem π U ?_ ?_
  · rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hfst]
  · intro t
    have := hU t
    simp only [Scheme.Hom.comp_apply] at this ⊢
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← pullback.condition]
    simpa [Scheme.Hom.comp_apply] using this

/-- Points of `X ×_B B'` over `U` lie in the image of a lift `T ⟶ X ×_B B'` of `a : T ⟶ X`
that is an isomorphism over `f⁻¹U`, when `π` is an isomorphism over `U`. -/
private theorem mem_range_lift_of_apply_mem {X B B' T : Scheme.{u}} (f : X ⟶ B) (π : B' ⟶ B)
    (U : B.Opens) [IsIso (π ∣_ U)] (a : T ⟶ X) (b : T ⟶ B') (w : a ≫ f = b ≫ π)
    [IsIso (a ∣_ (f ⁻¹ᵁ U))] {p : ↥(pullback f π)} (hp : f (pullback.fst f π p) ∈ U) :
    p ∈ Set.range (pullback.lift a b w) := by
  have hp' : p ∈ pullback.fst f π ⁻¹ᵁ (f ⁻¹ᵁ U) := hp
  have key : (pullback.fst f π ⁻¹ᵁ (f ⁻¹ᵁ U)).ι = (pullback.fst f π ∣_ (f ⁻¹ᵁ U)) ≫
      inv (a ∣_ (f ⁻¹ᵁ U)) ≫ (a ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ≫ pullback.lift a b w := by
    refine pullback_hom_ext_of_apply_mem f π U ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← morphismRestrict_ι a (f ⁻¹ᵁ U), IsIso.inv_hom_id_assoc, morphismRestrict_ι]
    · intro t
      exact t.2
  have h := congrArg (fun m => m ⟨p, hp'⟩) key
  simp only [Scheme.Hom.comp_apply] at h
  exact ⟨_, h.symm⟩

/-- The range of a map out of an irreducible space lies in the closure of the image of the
generic point. -/
private theorem range_subset_closure_genericPoint {T P : Scheme.{u}} [IrreducibleSpace T]
    (α : T ⟶ P) : Set.range α ⊆ closure {α (genericPoint T)} := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ closure {genericPoint T} := by
    rw [(genericPoint_spec T).def]; trivial
  have := image_closure_subset_closure_image α.continuous ⟨x, hx, rfl⟩
  rwa [Set.image_singleton] at this

/-- The closure of a set between a point and the range of a map out of an irreducible space is the
closure of the image of the generic point. -/
private theorem closure_eq_closure_image_genericPoint {T P : Scheme.{u}} [IrreducibleSpace T]
    (α : T ⟶ P) (S : Set P) (h1 : α (genericPoint T) ∈ S) (h2 : S ⊆ Set.range α) :
    closure S = closure {α (genericPoint T)} :=
  le_antisymm (closure_minimal (h2.trans (range_subset_closure_genericPoint α)) isClosed_closure)
    (closure_mono (Set.singleton_subset_iff.2 h1))

/-- A morphism from a reduced scheme whose range lies in a closed set factors through the reduced
closed subscheme on this set. -/
private theorem exists_lift_vanishingIdeal {T P : Scheme.{u}} [IsReduced T] (α : T ⟶ P)
    (C : TopologicalSpace.Closeds P) (h : Set.range α ⊆ C) :
    ∃ α' : T ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme,
      α' ≫ (Scheme.IdealSheafData.vanishingIdeal C).subschemeι = α := by
  refine ⟨IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal C).subschemeι α ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
  rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure]
  exact closure_minimal h C.isClosed

/-- The reduced closed subscheme on the closure of the image of the generic point of an integral
scheme `T` is integral, and `α` factors through it by a dominant morphism. -/
private theorem exists_factor_of_eq_closure {T P : Scheme.{u}} [IsIntegral T] (α : T ⟶ P)
    (C : TopologicalSpace.Closeds P) (hC : (C : Set P) = closure {α (genericPoint T)})
    (I' : P.IdealSheafData) (hI' : I' = Scheme.IdealSheafData.vanishingIdeal C) :
    ∃ α' : T ⟶ I'.subscheme, α' ≫ I'.subschemeι = α ∧ IsIntegral I'.subscheme ∧
      IsDominant α' := by
  subst hI'
  obtain ⟨α', hα'⟩ := exists_lift_vanishingIdeal α C (hC ▸ range_subset_closure_genericPoint α)
  have hrangeι : Set.range (Scheme.IdealSheafData.vanishingIdeal C).subschemeι = (C : Set P) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hy : closure {α' (genericPoint T)} = Set.univ := by
    rw [(Scheme.IdealSheafData.vanishingIdeal C).subschemeι.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, ← Scheme.Hom.comp_apply, hα', ← hC, ← hrangeι]
    exact Set.preimage_range _
  have hirr : IsIrreducible (Set.univ : Set (Scheme.IdealSheafData.vanishingIdeal C).subscheme) :=
    hy ▸ isIrreducible_singleton.closure
  haveI : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    { toPreirreducibleSpace := ⟨hirr.isPreirreducible⟩
      toNonempty := ⟨hirr.nonempty.some⟩ }
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal C
  haveI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨α', hα', inferInstance, ⟨?_⟩⟩
  rw [DenseRange, dense_iff_closure_eq]
  exact Set.eq_univ_of_subset (closure_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩)) hy

/-- The stalk of an ideal sheaf at a generization `y` of `x` is generated by the image of its
stalk at `x`. -/
private theorem stalk_map_stalkSpecializes_aux {X : Scheme.{u}} (I : X.IdealSheafData) {x y : X}
    (h : y ⤳ x) :
    (IdealSheafData.stalk I x).map (X.presheaf.stalkSpecializes h).hom =
      IdealSheafData.stalk I y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hyU : y ∈ U := h.mem_open U.isOpen hxU
  rw [IdealSheafData.stalk_eq_map_germ I x ⟨U, hU⟩ hxU,
    IdealSheafData.stalk_eq_map_germ I y ⟨U, hU⟩ hyU, Ideal.map_map, ← CommRingCat.hom_comp,
    TopCat.Presheaf.germ_stalkSpecializes]

/-- The pull-back of an effective Cartier divisor `J` along a morphism from an integral scheme
whose generic point avoids the support of `J` is an effective Cartier divisor: a local generator
of `J` restricts to a nonzero element of each local ring. -/
private theorem isEffectiveCartierDivisor_comap_of_genericPoint_notMem_aux {Y Z : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsIntegral Z] [IsLocallyNoetherian Z] (J : Y.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) (g : Z ⟶ Y)
    (hη : g (genericPoint Z) ∉ J.support) :
    Stacks.Divisors.IsEffectiveCartierDivisor (J.comap g) := by
  refine isEffectiveCartierDivisor_of_stalk_regular_principal _ fun t _ => ?_
  obtain ⟨h, -, hgen⟩ :=
    AlgebraicGeometry.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor J hJ (g t)
  have hst : IdealSheafData.stalk (J.comap g) t = Ideal.span {(g.stalkMap t).hom h} := by
    rw [AlgebraicGeometry.stalk_comap, hgen, Ideal.map_span, Set.image_singleton]
  refine ⟨(g.stalkMap t).hom h, IsRegular.of_ne_zero ?_, hst⟩
  intro h0
  have hsp : genericPoint Z ⤳ t := genericPoint_specializes t
  have hη' : genericPoint Z ∉ (J.comap g).support := by
    intro hm
    have h' : genericPoint Z ∈ ((J.comap g).support : Set Z) := hm
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage] at h'
    exact hη h'
  rw [← Stacks.Divisors.stalk_eq_top_iff_notMem_support, ← stalk_map_stalkSpecializes_aux _ hsp,
    hst, h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.map_bot] at hη'
  exact bot_ne_top hη'

/-- An integral scheme is reduced. -/
private theorem isReduced_of_isIntegral_aux (X : Scheme.{u}) [IsIntegral X] : IsReduced X :=
  inferInstance

/-- The generic point of an irreducible sober space lies in every nonempty open set. -/
private theorem genericPoint_mem_of_isOpen {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [QuasiSober X] {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) : genericPoint X ∈ s := by
  have := (genericPoint_spec X).mem_open_set_iff hs
  have h2 : ((⊤ : Set X) ∩ s).Nonempty := by simpa using hne
  simpa using this.2 h2

/-- **The normalized blow-up of the pulled-back ideal is the normalized main component.** Let
`f : X ⟶ B` be a dominant morphism of normal varieties over `k`, `I ≠ ⊥` an ideal sheaf on `B`,
`π_B = normalizedBlowUp I hI : B_I ⟶ B`, `π_X = normalizedBlowUp (I.comap f) hJ : X' ⟶ X`, and
`f' : X' ⟶ B_I` the lift of `f` with `f' ≫ π_B = π_X ≫ f`. Let `Y` be the main component of
`X ×_B B_I` with respect to `V(I)` and `ν : Yᵛ ⟶ Y` its normalization. Then
`(π_X, f') : X' ⟶ X ×_B B_I` is an isomorphism `X' ≅ Yᵛ` followed by `ν` and the inclusion of
`Y`. -/
@[mmp "lem_tsr_ak_normalized_blowup_main_component"]
public theorem exists_iso_normalization_mainComponent_normalizedBlowUp
    {k : Type u} [Field k] {X B : Scheme.{u}}
    (fX : X ⟶ Spec (.of k)) [IsVariety k fX] [IsNormal X]
    (fB : B ⟶ Spec (.of k)) [IsVariety k fB] [IsNormal B]
    (f : X ⟶ B) [IsDominant f] (I : B.IdealSheafData) (hI0 : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (hJ : ∀ U : (blowUp (I.comap f)).Opens, IsCompact (U : Set (blowUp (I.comap f))) →
      (irreducibleComponents U).Finite)
    (f' : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap f)) hJ ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI)
    (hf' : normalizedBlowUp (I.comap f) hJ ≫ f = f' ≫ normalizedBlowUp I hI)
    (hY : ∀ U : (mainComponent f (normalizedBlowUp I hI) I.support).subscheme.Opens,
      IsCompact (U : Set (mainComponent f (normalizedBlowUp I hI) I.support).subscheme) →
      (irreducibleComponents U).Finite) :
    ∃ e : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap f)) hJ ≅
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY,
      e.hom ≫ Stacks.AlgebraicGeometry.Normalization.normalization
          (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY ≫
        (mainComponent f (normalizedBlowUp I hI) I.support).subschemeι =
      pullback.lift (normalizedBlowUp (I.comap f) hJ) f' hf' := by
  haveI : IsIntegral X := IsVariety.toIsIntegral (k := k) (f := fX)
  haveI : IsIntegral B := IsVariety.toIsIntegral (k := k) (f := fB)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian fB
  have hJ0 : I.comap f ≠ ⊥ := Scheme.IdealSheafData.comap_ne_bot f I hI0
  obtain ⟨hvJ, hnJ⟩ := isVariety_normalizedBlowUp_and_isNormal fX (I.comap f) hJ0 hJ
  obtain ⟨hvI, hnI⟩ := isVariety_normalizedBlowUp_and_isNormal fB I hI0 hI
  obtain ⟨hbI, -, hcI, hisoμB⟩ :=
    Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso fB I hI0
  obtain ⟨hbJ, -, -, hisoμX⟩ :=
    Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
      fX (I.comap f) hJ0
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (I.comap f)) hJ) := hvJ.toIsIntegral
  haveI := hnJ
  haveI : IsIntegral (blowUp (I.comap f)) := hbJ.toIsIntegral
  haveI : IsIntegral (blowUp I) := hbI.toIsIntegral
  have hUe : (I.comap f).support.compl = f ⁻¹ᵁ I.support.compl := by
    refine TopologicalSpace.Opens.ext ?_
    ext x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  haveI hisoB : IsIso (normalizedBlowUp I hI ∣_ I.support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support I hI
  haveI hisoX : IsIso (normalizedBlowUp (I.comap f) hJ ∣_ (f ⁻¹ᵁ I.support.compl)) := by
    have := isIso_normalizedBlowUp_restrict_compl_support (I.comap f) hJ
    rwa [hUe] at this
  have hUne : ((I.support : Set B)ᶜ).Nonempty :=
    (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top I hI0).1
  have hηBU : genericPoint B ∈ I.support.compl :=
    genericPoint_mem_of_isOpen I.support.isClosed.isOpen_compl hUne
  have hηX : f (genericPoint X) = genericPoint B := genericPoint_eq_of_isDominant f
  have hηXU : genericPoint X ∈ f ⁻¹ᵁ I.support.compl := by
    show f _ ∈ I.support.compl
    rw [hηX]; exact hηBU
  haveI hdomπX : IsDominant (normalizedBlowUp (I.comap f) hJ) :=
    ⟨denseRange_of_isIso_restrict_aux' _ (f ⁻¹ᵁ I.support.compl)
      ((f ⁻¹ᵁ I.support.compl).isOpen.dense ⟨_, hηXU⟩)⟩
  have hηX' : normalizedBlowUp (I.comap f) hJ (genericPoint
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (I.comap f)) hJ)) = genericPoint X := genericPoint_eq_of_isDominant _
  set α := pullback.lift (normalizedBlowUp (I.comap f) hJ) f' hf' with hα
  have hfstα : ∀ x, pullback.fst f (normalizedBlowUp I hI) (α x) =
      normalizedBlowUp (I.comap f) hJ x :=
    fun x => by rw [← Scheme.Hom.comp_apply, hα, pullback.lift_fst]
  set S : Set ↥(pullback f (normalizedBlowUp I hI)) :=
    (((pullback.fst f (normalizedBlowUp I hI) ≫ f) ⁻¹ᵁ I.support.compl :
      (pullback f (normalizedBlowUp I hI)).Opens) : Set ↥(pullback f (normalizedBlowUp I hI)))
    with hS
  have hS1 : α (genericPoint _) ∈ S := by
    show (pullback.fst f (normalizedBlowUp I hI) ≫ f) (α (genericPoint _)) ∈ I.support.compl
    rw [Scheme.Hom.comp_apply, hfstα, hηX', hηX]
    exact hηBU
  have hS2 : S ⊆ Set.range α := fun p hp =>
    mem_range_lift_of_apply_mem f (normalizedBlowUp I hI) I.support.compl
      (normalizedBlowUp (I.comap f) hJ) f' hf' hp
  have hC : ((TopologicalSpace.Closeds.closure S : TopologicalSpace.Closeds _) :
      Set ↥(pullback f (normalizedBlowUp I hI))) = closure {α (genericPoint _)} := by
    rw [TopologicalSpace.Closeds.coe_closure]
    exact closure_eq_closure_image_genericPoint α S hS1 hS2
  obtain ⟨α', hα', hYint, hαdom⟩ := exists_factor_of_eq_closure α
    (TopologicalSpace.Closeds.closure S) hC (mainComponent f (normalizedBlowUp I hI) I.support) rfl
  haveI := hYint
  haveI hYvint : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY) :=
    Scheme.isIntegral_normalizationScheme _ hY
  haveI hYvnorm : IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY) :=
    Scheme.isNormal_normalizationScheme _ hY
  haveI hνdom : IsDominant (Stacks.AlgebraicGeometry.Normalization.normalization
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY) :=
    haveI := Scheme.surjective_normalization
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY
    ⟨(Scheme.Hom.surjective (Scheme.normalization
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)).denseRange⟩
  have hα'η : α' (genericPoint (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (I.comap f)) hJ)) =
      genericPoint (mainComponent f (normalizedBlowUp I hI) I.support).subscheme :=
    genericPoint_eq_of_isDominant α'
  obtain ⟨β, hβ, -⟩ : ∃! β : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (I.comap f)) hJ ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY,
      β ≫ Stacks.AlgebraicGeometry.Normalization.normalization
        (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY = α' :=
    Scheme.existsUnique_lift_normalization hY α' (fun ⟨η, hη⟩ => by
      rw [genericPoints_eq_singleton] at hη ⊢
      obtain rfl : η = genericPoint _ := hη
      rw [Set.mem_singleton_iff]
      exact hα'η)
  set ν := Stacks.AlgebraicGeometry.Normalization.normalization
    (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY with hν
  set ι := (mainComponent f (normalizedBlowUp I hI) I.support).subschemeι with hι
  set g1 := ν ≫ ι ≫ pullback.fst f (normalizedBlowUp I hI) with hg1
  set g2 := ν ≫ ι ≫ pullback.snd f (normalizedBlowUp I hI) with hg2
  have hg12 : g1 ≫ f = g2 ≫ normalizedBlowUp I hI := by
    rw [hg1, hg2, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      pullback.condition]
  have hνη : ν (genericPoint (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)) =
      genericPoint (mainComponent f (normalizedBlowUp I hI) I.support).subscheme :=
    genericPoint_eq_of_isDominant ν
  have hg1η : g1 (genericPoint (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)) = genericPoint X := by
    rw [hg1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hνη, ← hα'η,
      ← Scheme.Hom.comp_apply α' ι, hι, hα', hfstα, hηX']
  haveI : LocallyOfFiniteType (blowUpToBase I ≫ fB) := hbI.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I ≫ fB)
  haveI : LocallyOfFiniteType (normalizedBlowUp I hI ≫ fB) := hvI.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (normalizedBlowUp I hI) :=
    LocallyOfFiniteType.of_comp (f := normalizedBlowUp I hI) (g := fB) inferInstance
  haveI : LocallyOfFiniteType fX := IsVariety.toLocallyOfFiniteType (k := k) (f := fX)
  haveI : LocallyOfFiniteType (ι ≫ pullback.fst f (normalizedBlowUp I hI) ≫ fX) := inferInstance
  haveI : IsLocallyNoetherian (mainComponent f (normalizedBlowUp I hI) I.support).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ pullback.fst f (normalizedBlowUp I hI) ≫ fX)
  haveI hνfin : IsFinite ν :=
    Scheme.isFinite_normalization
      (isNagataScheme_of_locallyOfFiniteType_over_field k
        (ι ≫ pullback.fst f (normalizedBlowUp I hI) ≫ fX)) hY
  haveI : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  have hcart : Stacks.Divisors.IsEffectiveCartierDivisor ((I.comap f).comap g1) := by
    have hg1f : g1 ≫ f = (g2 ≫ Stacks.AlgebraicGeometry.Normalization.normalization
        (blowUp I) hI) ≫ blowUpToBase I := by
      rw [hg12, Category.assoc]; rfl
    rw [← Scheme.IdealSheafData.comap_comp, hg1f, Scheme.IdealSheafData.comap_comp]
    refine isEffectiveCartierDivisor_comap_of_genericPoint_notMem_aux _ hcI _ ?_
    intro h
    have h' : (g2 ≫ Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI)
        (genericPoint (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)) ∈
        ((I.comap (blowUpToBase I)).support : Set (blowUp I)) := h
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, ← Scheme.Hom.comp_apply, ← hg1f, Scheme.Hom.comp_apply, hg1η, hηX] at h'
    exact absurd h' hηBU
  obtain ⟨lam, hlam, -⟩ := existsUnique_comp_blowUpToBase_eq' (I.comap f) g1 hcart
  have hηJ : genericPoint X ∈ (I.comap f).support.compl := by rw [hUe]; exact hηXU
  haveI : IsDominant (blowUpToBase (I.comap f)) :=
    ⟨denseRange_of_isIso_restrict_aux' _ (I.comap f).support.compl (by
      rw [hUe]; exact (f ⁻¹ᵁ I.support.compl).isOpen.dense ⟨_, hηXU⟩)⟩
  obtain ⟨δ, hδ, -⟩ : ∃! δ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap f)) hJ,
      δ ≫ Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap f)) hJ = lam :=
    Scheme.existsUnique_lift_normalization hJ lam (fun ⟨η, hη⟩ => by
      rw [genericPoints_eq_singleton] at hη ⊢
      obtain rfl : η = genericPoint _ := hη
      rw [Set.mem_singleton_iff]
      have h1 : blowUpToBase (I.comap f) (lam (genericPoint _)) = genericPoint X := by
        rw [← Scheme.Hom.comp_apply, hlam, hg1η]
      refine eq_of_apply_mem_aux' (blowUpToBase (I.comap f)) (I.comap f).support.compl ?_ ?_ ?_
      · show _ ∈ _
        rw [h1]; exact hηJ
      · show _ ∈ _
        rw [genericPoint_eq_of_isDominant (blowUpToBase (I.comap f))]; exact hηJ
      · rw [h1, genericPoint_eq_of_isDominant (blowUpToBase (I.comap f))])
  have hδπ : δ ≫ normalizedBlowUp (I.comap f) hJ = g1 := by
    have hδ' : δ ≫ Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap f)) hJ =
        lam := hδ
    have e : δ ≫ normalizedBlowUp (I.comap f) hJ =
        (δ ≫ Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap f)) hJ) ≫
          blowUpToBase (I.comap f) := by
      rw [Category.assoc]; rfl
    rw [e, hδ', hlam]
  haveI hredX' : IsReduced (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (I.comap f)) hJ) := isReduced_of_isIntegral_aux _
  haveI hredYv : IsReduced (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY) :=
    isReduced_of_isIntegral_aux _
  have hβg1 : β ≫ g1 = normalizedBlowUp (I.comap f) hJ := by
    rw [hg1, ← Category.assoc, hβ, ← Category.assoc, hα', hα, pullback.lift_fst]
  have hβδ : β ≫ δ = 𝟙 _ := by
    have hdenseX : Dense (((normalizedBlowUp (I.comap f) hJ) ⁻¹ᵁ (I.comap f).support.compl :
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (blowUp (I.comap f)) hJ).Opens) :
        Set (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (blowUp (I.comap f)) hJ)) :=
      IsOpen.dense (TopologicalSpace.Opens.isOpen _) ⟨genericPoint _, by
        show normalizedBlowUp (I.comap f) hJ (genericPoint
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (blowUp (I.comap f)) hJ)) ∈ (I.comap f).support.compl
        rw [hηX']; exact hηJ⟩
    have e₁ : (β ≫ δ) ≫ normalizedBlowUp (I.comap f) hJ = normalizedBlowUp (I.comap f) hJ := by
      rw [Category.assoc, hδπ, hβg1]
    have e₂ : 𝟙 (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (I.comap f)) hJ) ≫ normalizedBlowUp (I.comap f) hJ =
        normalizedBlowUp (I.comap f) hJ := Category.id_comp _
    exact ext_of_comp_normalizedBlowUp (Z := X) (I.comap f) hJ (normalizedBlowUp (I.comap f) hJ)
      hdenseX (h₁ := β ≫ δ) (h₂ := 𝟙 _) e₁ e₂
  have hδf' : δ ≫ f' = g2 := by
    have hdenseY : Dense (((g2 ≫ normalizedBlowUp I hI) ⁻¹ᵁ I.support.compl :
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY).Opens) :
        Set (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)) :=
      IsOpen.dense (TopologicalSpace.Opens.isOpen _) ⟨genericPoint _, by
        show (g2 ≫ normalizedBlowUp I hI) (genericPoint
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY)) ∈ I.support.compl
        rw [← hg12, Scheme.Hom.comp_apply, hg1η, hηX]; exact hηBU⟩
    have e₁ : (δ ≫ f') ≫ normalizedBlowUp I hI = g2 ≫ normalizedBlowUp I hI := by
      rw [Category.assoc, ← hf', ← Category.assoc, hδπ, hg12]
    exact ext_of_comp_normalizedBlowUp I hI (g2 ≫ normalizedBlowUp I hI) hdenseY e₁ rfl
  obtain ⟨x0, -, huq⟩ : ∃! x : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (mainComponent f (normalizedBlowUp I hI) I.support).subscheme hY, x ≫ ν = ν :=
    Scheme.existsUnique_lift_normalization hY ν
      (fun η => Scheme.normalization_mem_genericPoints _ hY η.2)
  have hδα' : δ ≫ α' = ν := by
    rw [← cancel_mono ι, Category.assoc, hα']
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hα, pullback.lift_fst, hδπ, hg1, Category.assoc]
    · rw [Category.assoc, hα, pullback.lift_snd, hδf', hg2, Category.assoc]
  have hδβ : δ ≫ β = 𝟙 _ := by
    refine (huq _ ?_).trans (huq _ (Category.id_comp _)).symm
    show (δ ≫ β) ≫ ν = ν
    rw [Category.assoc, hβ, hδα']
  refine ⟨⟨β, δ, hβδ, hδβ⟩, ?_⟩
  show β ≫ ν ≫ ι = α
  rw [← Category.assoc, hβ, hα']

end MMP

end
