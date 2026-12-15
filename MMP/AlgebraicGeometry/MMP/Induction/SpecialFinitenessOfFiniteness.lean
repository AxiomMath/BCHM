module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.SpecialFinitenessOneComponent
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearUnion
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearStrictTransform
public import MMP.AlgebraicGeometry.Normalization.DominantFactorsThroughNormalization
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOfComp
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Positivity.Ample.VeryAmpleIsAmple
public import MMP.AlgebraicGeometry.Divisor.VeryAmpleSections

/-!
# Finiteness of models in dimension `n` implies special finiteness in dimension `n + 1`

If finiteness of models (`BCHM.FinitenessOfModels`) holds in dimension `n`, then special
finiteness (`BCHM.SpecialFiniteness`) holds in dimension `n + 1`.

The proof shows that `A = A'/k` has the required property for every effective `A'` in a very ample
linear system `|H|`. After replacing `U` by the normalization of `π(X)`, so that `π` is surjective,
one fixes the set `𝔉 ⊆ 𝔈` of exceptional divisors and a component `T` of `S` which is not
contracted; restricting to `T`, a variety of dimension `n`, finiteness of models gives finitely
many birational contractions such that every model in the special family is an isomorphism near the
transform of `T` after one of them. Recording, for each non-contracted component, which of these
works gives finitely many types, and two models of the same type differ by an isomorphism near the
transform of each component of `S`, hence near the transform of `S`.

## Main results

* `BCHM.FinitenessOfModels.specialFiniteness_succ`: finiteness of models in dimension `n` implies
  special finiteness in dimension `n + 1`.

## Implementation notes

The source states the lemma for `n ≥ 1` as "finiteness of models in dimension `n - 1` implies
special finiteness in dimension `n`"; here the dimension is written `n + 1`, which is the same
statement without the truncated subtraction.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.FinitenessOfModels

section Base

/-- A finite birational morphism of integral schemes is an isomorphism over a dense open. -/
private theorem exists_dense_open_isIso_of_isBirationalMorphism {V Vν : Scheme.{0}} [IsIntegral V]
    [IsIntegral Vν] {ν : Vν ⟶ V} [IsFinite ν] (hν : Mori.IsBirationalMorphism ν) :
    ∃ V₀ : V.Opens, Dense (V₀ : Set V) ∧ IsIso (ν ∣_ V₀) := by
  haveI : Finite (irreducibleComponents V) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents Vν) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  exact exists_dense_open_isIso_morphismRestrict_of_isBirational ν
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hν) (Or.inr inferInstance)
    (Or.inl ⟨inferInstance, inferInstance⟩)

/-- Two morphisms from an integral scheme which agree after a separated morphism that is an
isomorphism over an open meeting the image agree. -/
private theorem eq_of_comp_eq_of_isIso_restrict {V Vν Y : Scheme.{0}} [IsIntegral Y]
    {ν : Vν ⟶ V} [IsSeparated ν] {V₀ : V.Opens} (hiso : IsIso (ν ∣_ V₀))
    (g₁ g₂ : Y ⟶ Vν) (h : g₁ ≫ ν = g₂ ≫ ν) (y₀ : Y) (hy₀ : (g₂ ≫ ν) y₀ ∈ V₀) : g₁ = g₂ := by
  set U : Y.Opens := (g₂ ≫ ν) ⁻¹ᵁ V₀
  have hU : y₀ ∈ U := hy₀
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hU⟩⟩
  have hle : ∀ g : Y ⟶ Vν, g ≫ ν = g₂ ≫ ν → U ≤ g ⁻¹ᵁ (ν ⁻¹ᵁ V₀) := by
    intro g hg x hx
    show ν (g x) ∈ V₀
    rw [← Scheme.Hom.comp_apply, hg]
    exact hx
  have hres : ∀ g : Y ⟶ Vν, (hg : g ≫ ν = g₂ ≫ ν) →
      g.resLE (ν ⁻¹ᵁ V₀) U (hle g hg) ≫ ((ν ∣_ V₀) ≫ V₀.ι) = U.ι ≫ (g₂ ≫ ν) := by
    intro g hg
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hg]
  have hmono : Mono ((ν ∣_ V₀) ≫ V₀.ι) := mono_comp _ _
  have heq : g₁.resLE (ν ⁻¹ᵁ V₀) U (hle g₁ h) = g₂.resLE (ν ⁻¹ᵁ V₀) U (hle g₂ rfl) :=
    (cancel_mono ((ν ∣_ V₀) ≫ V₀.ι)).mp ((hres g₁ h).trans (hres g₂ rfl).symm)
  refine ext_of_isDominant_of_isSeparated ν h U.ι ?_
  rw [← Scheme.Hom.resLE_comp_ι g₁ (hle g₁ h), ← Scheme.Hom.resLE_comp_ι g₂ (hle g₂ rfl), heq]

/-- A morphism from a reduced scheme whose range lies in the closure of the range of a
quasi-compact `π` factors through the scheme-theoretic image of `π`. -/
private theorem exists_lift_image {X Y U : Scheme.{0}} [IsReduced Y] (π : X ⟶ U) [QuasiCompact π]
    (g : Y ⟶ U) (h : Set.range g ⊆ closure (Set.range π)) :
    ∃ g₀ : Y ⟶ π.image, g₀ ≫ π.imageι = g := by
  refine ⟨IsClosedImmersion.lift π.imageι g ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot g,
    ← Scheme.nilradical_eq_bot (X := Y), ← Scheme.IdealSheafData.vanishingIdeal_top,
    Scheme.IdealSheafData.map_vanishingIdeal]
  refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp ?_
  intro y hy
  refine closure_minimal ?_ (π.ker.support).isClosed hy
  rintro _ ⟨z, -, rfl⟩
  have := h ⟨z, rfl⟩
  rwa [← Scheme.Hom.support_ker] at this

/-- **Reduction to a surjective projective base.** For a projective morphism `π : X ⟶ U` from a
normal integral scheme to a projective complex variety there are a normal projective variety `U₁`,
a separated morphism `ι : U₁ ⟶ U` (the normalization of the closure of `π(X)`) and a surjective
projective morphism `π₁ : X ⟶ U₁` with `π₁ ≫ ι = π`. A morphism from a normal integral scheme whose
image has the same closure as `π` factors through `ι`, and morphisms into `U₁` from an integral
scheme with the same image closure as `π` are determined by their composite with `ι`. -/
private theorem exists_normal_base {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUp : Mori.IsProjectiveVariety ℂ sU) [IsIntegral X] [IsNormal X] {π : X ⟶ U}
    (hπ : IsGrothendieckProjective π) :
    ∃ (U₁ : Scheme.{0}) (ι : U₁ ⟶ U) (π₁ : X ⟶ U₁),
      Mori.IsNormalVariety ℂ (ι ≫ sU) ∧ Mori.IsProjectiveVariety ℂ (ι ≫ sU) ∧
      π₁ ≫ ι = π ∧ Surjective π₁ ∧ IsGrothendieckProjective π₁ ∧ IsSeparated ι ∧
      (∀ (Y : Scheme.{0}) [IsIntegral Y] [IsNormal Y] (πY : Y ⟶ U),
        closure (Set.range πY) = closure (Set.range π) → ∃ πY₁ : Y ⟶ U₁, πY₁ ≫ ι = πY) ∧
      (∀ (W : Scheme.{0}) [IsIntegral W] (g₁ g₂ : W ⟶ U₁), g₁ ≫ ι = g₂ ≫ ι →
        closure (Set.range (g₂ ≫ ι)) = closure (Set.range π) → g₁ = g₂) := by
  classical
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : IsProper π := IsProjective.isProper hπ
  haveI : QuasiCompact π := inferInstance
  haveI : IsIntegral π.image := Scheme.Hom.isIntegral_image π
  have hπ₀ : IsProjective π.toImage := by
    refine IsProjective.of_comp _ π.imageι ?_
    rw [π.toImage_imageι]
    exact hπ
  haveI : IsDominant π.toImage := inferInstance
  haveI : IsProper π.toImage := IsProjective.isProper hπ₀
  have hπ₀s : Surjective π.toImage := ⟨Set.range_eq_univ.mp (by
    rw [← π.toImage.isClosedMap.isClosed_range.closure_eq, π.toImage.denseRange.closure_eq])⟩
  haveI hvar : AlgebraicGeometry.IsVariety ℂ (π.imageι ≫ sU) := ⟨⟩
  have hvar' : Mori.IsVariety ℂ (π.imageι ≫ sU) := hvar
  have hproj : Mori.IsProjectiveVariety ℂ (π.imageι ≫ sU) :=
    ⟨isProjectiveMorphism_isClosedImmersion_comp _ sU
      (AlgebraicGeometry.IsProjectiveVariety.isProjective)⟩
  obtain ⟨U₁, ν, hνn, hνf, hνb, -, -, hνp⟩ := exists_normalization_of_isVariety _ hvar'
  haveI := hνf
  haveI : IsIntegral U₁ := hνn.1.toIsIntegral
  obtain ⟨π₁, hπ₁, -⟩ := Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite hνb π.toImage
  have hrange : Set.range π = Set.range π.imageι := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨π.toImage x, by rw [← Scheme.Hom.comp_apply, π.toImage_imageι]⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hπ₀s.surj y
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, π.toImage_imageι]⟩
  have hcl : closure (Set.range π) = Set.range π.imageι := by
    rw [hrange]; exact π.imageι.isClosedEmbedding.isClosed_range.closure_eq
  have hπ₁c : π₁ ≫ (ν ≫ π.imageι) = π := by
    rw [← Category.assoc, hπ₁, π.toImage_imageι]
  haveI : IsSeparated (ν ≫ π.imageι) := inferInstance
  have hπ₁p : IsProjective π₁ := by
    refine IsProjective.of_comp π₁ (ν ≫ π.imageι) ?_
    rw [hπ₁c]; exact hπ
  haveI : IsProper π₁ := IsProjective.isProper hπ₁p
  obtain ⟨V₀, hV₀d, hV₀iso⟩ := exists_dense_open_isIso_of_isBirationalMorphism hνb
  have hV₀ne : (V₀ : Set π.image).Nonempty := hV₀d.nonempty
  have hsurj : Surjective π₁ := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    have hclosed : IsClosed (Set.range π₁) := π₁.isClosedMap.isClosed_range
    have hinj : Function.Injective (ν ∣_ V₀) := (Scheme.homeoOfIso (asIso (ν ∣_ V₀))).injective
    have hOsub : ((ν ⁻¹ᵁ V₀ : U₁.Opens) : Set U₁) ⊆ Set.range π₁ := by
      intro y hy
      obtain ⟨x, hx⟩ := hπ₀s.surj (ν y)
      have hx' : ν (π₁ x) = ν y := by
        rw [← Scheme.Hom.comp_apply, hπ₁]; exact hx
      have hπx : π₁ x ∈ (ν ⁻¹ᵁ V₀ : U₁.Opens) := by
        show ν (π₁ x) ∈ V₀
        rw [hx']; exact hy
      have hy' : y ∈ (ν ⁻¹ᵁ V₀ : U₁.Opens) := hy
      have key : ∀ p : (ν ⁻¹ᵁ V₀).toScheme, V₀.ι ((ν ∣_ V₀) p) = ν ((ν ⁻¹ᵁ V₀).ι p) := by
        intro p
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
      have : (⟨π₁ x, hπx⟩ : (ν ⁻¹ᵁ V₀).toScheme) = ⟨y, hy'⟩ := by
        apply hinj
        apply V₀.ι.isOpenEmbedding.injective
        exact (key ⟨π₁ x, hπx⟩).trans (hx'.trans (key ⟨y, hy'⟩).symm)
      exact ⟨x, congrArg Subtype.val this⟩
    obtain ⟨v, hv⟩ := hV₀ne
    obtain ⟨x, hx⟩ := hπ₀s.surj v
    have hxO : π₁ x ∈ (ν ⁻¹ᵁ V₀ : U₁.Opens) := by
      show ν (π₁ x) ∈ V₀
      rw [← Scheme.Hom.comp_apply, hπ₁, hx]; exact hv
    have hdense : Dense (Set.range π₁) :=
      ((ν ⁻¹ᵁ V₀ : U₁.Opens).isOpen.dense ⟨_, hxO⟩).mono hOsub
    rw [← hclosed.closure_eq]
    exact hdense.closure_eq
  refine ⟨U₁, ν ≫ π.imageι, π₁, ?_, ?_, hπ₁c, hsurj, hπ₁p, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]; exact hνn
  · rw [Category.assoc]; exact hνp hproj
  · intro Y _ _ πY hY
    obtain ⟨g₀, hg₀⟩ := exists_lift_image π πY (by rw [← hY]; exact subset_closure)
    haveI : IsDominant g₀ := by
      refine ⟨?_⟩
      have h1 : π.imageι '' closure (Set.range g₀) = Set.range π.imageι := by
        rw [← π.imageι.isClosedEmbedding.closure_image_eq, ← Set.range_comp]
        have : (π.imageι ∘ g₀) = πY := by
          funext y; rw [← hg₀]; rfl
        rw [this, hY, hcl]
      have h2 : closure (Set.range g₀) = Set.univ := by
        apply π.imageι.isClosedEmbedding.injective.image_injective
        rw [h1, Set.image_univ]
      exact dense_iff_closure_eq.mpr h2
    obtain ⟨g₁, hg₁, -⟩ := Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite hνb g₀
    refine ⟨g₁, ?_⟩
    rw [← Category.assoc, hg₁, hg₀]
  · intro W _ g₁ g₂ h hd
    have h' : g₁ ≫ ν = g₂ ≫ ν := by
      rw [← Category.assoc, ← Category.assoc] at h
      exact (cancel_mono π.imageι).mp h
    have hdr : DenseRange (g₂ ≫ ν) := by
      have h1 : π.imageι '' closure (Set.range (g₂ ≫ ν)) = Set.range π.imageι := by
        rw [← π.imageι.isClosedEmbedding.closure_image_eq, ← Set.range_comp]
        have : (π.imageι ∘ (g₂ ≫ ν)) = (g₂ ≫ ν ≫ π.imageι) := by
          funext y; rfl
        rw [this, hd, hcl]
      have h2 : closure (Set.range (g₂ ≫ ν)) = Set.univ := by
        apply π.imageι.isClosedEmbedding.injective.image_injective
        rw [h1, Set.image_univ]
      exact dense_iff_closure_eq.mpr h2
    obtain ⟨_, hpV, ⟨w, rfl⟩⟩ := hdr.inter_open_nonempty V₀ V₀.isOpen hV₀ne
    exact eq_of_comp_eq_of_isIso_restrict hV₀iso g₁ g₂ h' w hpV

end Base

section Transfer

/-- The closure of the range of a morphism does not change on precomposing with a dominant one. -/
private theorem closure_range_comp_of_isDominant {A B C : Scheme.{0}} (f : A ⟶ B) [IsDominant f]
    (h : B ⟶ C) : closure (Set.range (f ≫ h)) = closure (Set.range h) := by
  apply le_antisymm
  · exact closure_mono (by rintro _ ⟨a, rfl⟩; exact ⟨f a, rfl⟩)
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨b, rfl⟩
    have hb : b ∈ closure (Set.range f) := by
      rw [(f.denseRange).closure_range]; trivial
    have := image_closure_subset_closure_image h.continuous ⟨b, hb, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

/-- The partial map given by the inclusion of a dense open `U`, composed with `q`, represents
`q`. -/
private theorem toRationalMap_ι_comp {X Z : Scheme.{0}} {U : X.Opens} (hU : Dense (U : Set X))
    (q : X ⟶ Z) : (⟨U, hU, U.ι ≫ q⟩ : X.PartialMap Z).toRationalMap = q.toRationalMap := by
  change _ = q.toPartialMap.toRationalMap
  rw [← Scheme.PartialMap.restrict_toRationalMap q.toPartialMap U hU le_top]
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  change U.ι ≫ q = (X.isoOfEq rfl).hom ≫ (X.homOfLE (le_top : U ≤ ⊤) ≫ X.topIso.hom ≫ q)
  simp [Scheme.topIso_hom]

open MMP.Mori in
/-- **A weak log canonical model over a factor of the base.** If `φ` is a weak log canonical model
over `U`, with `π = π₁ ≫ ι` and `π_Y = π_{Y,1} ≫ ι` for projective `π₁`, `π_{Y,1}`, and `ι` is
injective enough that it can be cancelled in morphisms from integral schemes with dense image, then
`φ` is a weak log canonical model over `U₁`. -/
private theorem isWeakLogCanonicalModel_of_comp {X Y U₁ U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated] {ι : U₁ ⟶ U} {π₁ : X ⟶ U₁}
    {πY₁ : Y ⟶ U₁} (hπ₁ : IsGrothendieckProjective π₁) (hπY₁ : IsGrothendieckProjective πY₁)
    (hcan : ∀ (W : Scheme.{0}) [IsIntegral W] (g₁ g₂ : W ⟶ U₁), g₁ ≫ ι = g₂ ≫ ι →
      closure (Set.range (g₂ ≫ ι)) = closure (Set.range (π₁ ≫ ι)) → g₁ = g₂)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : RationalMap.IsWeakLogCanonicalModel sX sY (π₁ ≫ ι) (πY₁ ≫ ι) n K Δ φ) :
    RationalMap.IsWeakLogCanonicalModel sX sY π₁ πY₁ n K Δ φ := by
  have hbc := h.isNonPositive.isBirationalContractionOver
  have hov : φ.compHom (πY₁ ≫ ι) = (π₁ ≫ ι).toRationalMap := hbc.isOver
  have hover : φ.compHom πY₁ = π₁.toRationalMap := by
    obtain ⟨g, rfl⟩ : ∃ g : X.PartialMap Y, g.toRationalMap = φ := by
      obtain ⟨g, hg⟩ := Quotient.exists_rep φ
      exact ⟨g, hg⟩
    letI : X.Over U := ⟨π₁ ≫ ι⟩
    letI : Y.Over U := ⟨πY₁ ≫ ι⟩
    have h1 : g.toRationalMap.IsOver U := Scheme.RationalMap.isOver_iff.mpr hov
    have h3 : (g.compHom (πY₁ ≫ ι)).hom = g.domain.ι ≫ π₁ ≫ ι :=
      Scheme.PartialMap.isOver_iff.mp (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h1)
    haveI : Nonempty g.domain := by
      obtain ⟨x⟩ : Nonempty X := inferInstance
      obtain ⟨y, hy⟩ := g.dense_domain.nonempty
      exact ⟨⟨y, hy⟩⟩
    haveI : IsDominant g.domain.ι := ⟨by
      rw [DenseRange, Scheme.Opens.range_ι]; exact g.dense_domain⟩
    have h4 : g.hom ≫ πY₁ = g.domain.ι ≫ π₁ := by
      refine hcan g.domain.toScheme _ _ ?_ ?_
      · exact h3
      · rw [Category.assoc, closure_range_comp_of_isDominant]
    change (g.compHom πY₁).toRationalMap = π₁.toRationalMap
    rw [← toRationalMap_ι_comp g.dense_domain π₁]
    congr 1
    unfold Scheme.PartialMap.compHom
    rw [h4]
  refine ⟨h.isLogCanonical, h.isQuasiProjectiveVariety_target, ⟨⟨hπ₁, hπY₁, hbc.isBirational,
    hover, hbc.isMorphismInCodimOne, hbc.not_isInverseExceptional⟩,
    h.isNonPositive.exists_commonResolution⟩, ?_⟩
  have hnef := h.isRelativelyNef
  obtain ⟨m, r, L, hL, hD, hC⟩ := hnef
  refine ⟨m, r, L, hL, hD, fun C hCc x hx => hC C ?_ x hx⟩
  intro z hz
  exact congrArg ι (hCc z hz)

end Transfer

section Birational

variable {X Y Z : Scheme.{0}}

/-- The partial map underlying a partial isomorphism is dominant. -/
private theorem isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

/-- A birational rational map is dominant. -/
private theorem isDominant_of_isBirational {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr (isDominant_toPartialMap_hom e)

/-- A representative of a composite: if `f` maps a dense open `O ⊆ dom f` into `dom g` through
`β`, then `g ∘ f` is represented on `O` by `β` followed by `g`. -/
private theorem comp_toRationalMap_eq [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl

/-- A birational map followed by its inverse is the identity. -/
private theorem comp_eq_id_of_isInverse [IsIntegral X] [Nonempty Y]
    {f : X.RationalMap Y} [f.IsDominant] {h : Y.RationalMap X}
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  have := isDominant_toPartialMap_hom e
  rw [comp_toRationalMap_eq e.toPartialMap e.symm.toPartialMap (O := e.source) e.dense_source le_rfl
    e.iso.hom (by
      change e.iso.hom ≫ e.target.ι = X.homOfLE le_rfl ≫ e.iso.hom ≫ e.target.ι
      rw [Scheme.homOfLE_rfl, Category.id_comp])]
  have : (⟨e.source, e.dense_source, e.iso.hom ≫ e.symm.toPartialMap.hom⟩ : X.PartialMap X) =
      ⟨e.source, e.dense_source, e.source.ι ≫ 𝟙 X⟩ := by
    congr 1
    change e.iso.hom ≫ e.iso.inv ≫ e.source.ι = _
    simp
  exact (congrArg Scheme.PartialMap.toRationalMap this).trans (toRationalMap_ι_comp _ (𝟙 X))

/-- The target of a birational map from an irreducible scheme is irreducible. -/
private theorem irreducibleSpace_of_isBirational [IrreducibleSpace X] [Nonempty Y]
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ) : IrreducibleSpace Y := by
  obtain ⟨e, -⟩ := hφ
  obtain ⟨y, hy⟩ := e.dense_target.nonempty
  haveI : Nonempty e.target.toScheme := ⟨⟨y, hy⟩⟩
  haveI : Nonempty e.source.toScheme := ⟨e.iso.inv ⟨y, hy⟩⟩
  haveI : IrreducibleSpace e.source.toScheme :=
    e.source.ι.isOpenEmbedding.irreducibleSpace
  haveI : IrreducibleSpace e.target.toScheme :=
    Function.Surjective.irreducibleSpace (f := e.iso.hom) e.iso.hom.continuous (by
      intro b
      exact ⟨e.iso.inv b, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have h1 : IsIrreducible (Set.range e.target.ι) := by
    have := (IrreducibleSpace.isIrreducible_univ e.target.toScheme).image e.target.ι
      e.target.ι.continuous.continuousOn
    rwa [Set.image_univ] at this
  have h2 : IsIrreducible (Set.univ : Set Y) := by
    have := h1.closure
    rwa [(e.target.ι.denseRange).closure_range] at this
  exact (irreducibleSpace_def Y).mpr h2

/-- Composition on the left respects equality of the first map. -/
private theorem comp_eq_comp_of_eq [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} [f.IsDominant] [f'.IsDominant] (h : f = f') (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

/-- If `φ` is birational, every rational map out of its source factors through `φ`. -/
private theorem exists_comp_eq [IsIntegral X] [Nonempty Y] {φ : X.RationalMap Y} [φ.IsDominant]
    (hφ : Mori.RationalMap.IsBirational φ) (ψ : X.RationalMap Z) :
    ∃ χ : Y.RationalMap Z, φ.comp χ = ψ := by
  haveI : IrreducibleSpace Y := irreducibleSpace_of_isBirational hφ
  haveI : hφ.inverse.IsDominant := isDominant_of_isBirational hφ.isBirational_inverse
  haveI : Nonempty X := inferInstance
  refine ⟨hφ.inverse.comp ψ, ?_⟩
  have h1 := comp_eq_id_of_isInverse hφ.isInverse_inverse
  calc φ.comp (hφ.inverse.comp ψ) = (φ.comp hφ.inverse).comp ψ :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (Scheme.RationalMap.id X).comp ψ := comp_eq_comp_of_eq h1 ψ
    _ = ψ := Scheme.RationalMap.id_comp ψ

/-- If `χ` is an isomorphism `O₁ ≅ O₂` near a nonempty open `O₁ ⊆ Y` and `φ.comp χ = ψ`, then `ψ`
is represented by a partial map on a dense open of `X` which factors through `O₁` and then
`ι`. -/
private theorem exists_partialMap_of_isIsoNear [IsIntegral X] [Nonempty Y]
    {φ : X.RationalMap Y} [φ.IsDominant] {χ : Y.RationalMap Z} {ψ : X.RationalMap Z}
    (hψ : φ.comp χ = ψ) {O₁ : Y.Opens} {O₂ : Z.Opens} (hne : (O₁ : Set Y).Nonempty)
    (ι : O₁.toScheme ≅ O₂.toScheme) (g' : Y.PartialMap Z) (hg' : g'.toRationalMap = χ)
    (hO : O₁ ≤ g'.domain) (hι : Y.homOfLE hO ≫ g'.hom = ι.hom ≫ O₂.ι) :
    ∃ (g : X.PartialMap Y) (a : g.domain.toScheme ⟶ O₁.toScheme),
      g.toRationalMap = φ ∧ a ≫ O₁.ι = g.hom ∧
      (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O₂.ι)).toRationalMap = ψ := by
  obtain ⟨f, rfl⟩ : ∃ f : X.PartialMap Y, f.toRationalMap = φ := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep φ
    exact ⟨g, hg⟩
  haveI : IsDominant f.hom := (Scheme.PartialMap.isDominant_toRationalMap_iff f).mp ‹_›
  obtain ⟨y, hy⟩ := hne
  obtain ⟨_, hz, ⟨x, rfl⟩⟩ := (f.hom.denseRange).inter_open_nonempty O₁ O₁.isOpen ⟨y, hy⟩
  let V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ O₁
  let W : X.Opens := f.domain.ι ''ᵁ V
  have hxW : f.domain.ι x ∈ W := ⟨x, hz, rfl⟩
  have hW : Dense (W : Set X) := W.isOpen.dense ⟨_, hxW⟩
  have hWf : W ≤ f.domain := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  let g : X.PartialMap Y := f.restrict W hW hWf
  have hrange : Set.range (X.homOfLE hWf ≫ f.hom) ⊆ Set.range O₁.ι := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, hv, hvw⟩ := w.2
    have : (X.homOfLE hWf ≫ f.hom) w = f.hom v := by
      have hw : X.homOfLE hWf w = v := by
        apply f.domain.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        exact hvw.symm
      rw [Scheme.Hom.comp_apply, hw]
    rw [this, Scheme.Opens.range_ι]
    exact hv
  let a : W.toScheme ⟶ O₁.toScheme := IsOpenImmersion.lift O₁.ι (X.homOfLE hWf ≫ f.hom) hrange
  have ha : a ≫ O₁.ι = X.homOfLE hWf ≫ f.hom := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g, a, Scheme.PartialMap.restrict_toRationalMap f W hW hWf, ha, ?_⟩
  rw [← hψ, ← hg']
  haveI : IsDominant f.hom := ‹_›
  rw [comp_toRationalMap_eq f g' (O := W) hW hWf (a ≫ Y.homOfLE hO) (by
    rw [Category.assoc, Scheme.homOfLE_ι, ha])]
  congr 1
  change (⟨W, hW, a ≫ ι.hom ≫ O₂.ι⟩ : X.PartialMap Z) = ⟨W, hW, (a ≫ Y.homOfLE hO) ≫ g'.hom⟩
  rw [Category.assoc, hι]

end Birational

section Aux

/-- A variety over a field is a separated scheme. -/
private theorem isSeparated_of_isVariety {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    (h : AlgebraicGeometry.IsVariety ℂ sY) : Y.IsSeparated := by
  haveI := h.toIsSeparated
  refine ⟨?_⟩
  have h1 : IsSeparated (sY ≫ Limits.terminal.from (Spec (.of ℂ))) := inferInstance
  rwa [Limits.terminal.comp_from] at h1

/-- **The closure of the image of a base is determined by a map over it.** If `φ : X ⤏ Y` is
birational and a map over `U`, then `π_Y(Y)` and `π(X)` have the same closure. -/
private theorem closure_range_eq_of_isOver {X Y U : Scheme.{0}} [IsReduced X] [U.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (hov : Flips.RationalMap.IsOver π πY φ) :
    closure (Set.range πY) = closure (Set.range π) := by
  obtain ⟨f, rfl⟩ : ∃ f : X.PartialMap Y, f.toRationalMap = φ := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep φ
    exact ⟨g, hg⟩
  haveI : IsDominant f.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff f).mp (isDominant_of_isBirational hφ)
  letI : X.Over U := ⟨π⟩
  letI : Y.Over U := ⟨πY⟩
  have h1 : f.toRationalMap.IsOver U := Scheme.RationalMap.isOver_iff.mpr hov
  have h3 : (f.compHom πY).hom = f.domain.ι ≫ π :=
    Scheme.PartialMap.isOver_iff.mp (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h1)
  haveI : IsDominant f.domain.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]; exact f.dense_domain⟩
  have h4 : f.hom ≫ πY = f.domain.ι ≫ π := h3
  rw [← closure_range_comp_of_isDominant f.hom πY, h4, closure_range_comp_of_isDominant]

open MMP.Mori in
/-- A point of the support of the transform of `∑_{P ∈ S} P` lies on the transform of some `P`. -/
private theorem exists_of_mem_supp_transformDivisor_sum {X Y : Scheme.{0}} (ψ : X.RationalMap Y)
    (S : Finset (Mori.PrimeDivisor X)) {y : Y}
    (hy : y ∈ ((RationalMap.transformDivisor ψ (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set Y)) :
    ∃ P ∈ S, ∃ E : Mori.PrimeDivisor Y, RationalMap.transformPrimeDivisor ψ P = some E ∧
      y ∈ (E.support : Set Y) := by
  classical
  obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hy
  rw [map_sum] at hE
  have hE' : (∑ P ∈ S, RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ))) E ≠ 0 := hE
  rw [Finsupp.finset_sum_apply] at hE'
  obtain ⟨P, hPS, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE'
  refine ⟨P, hPS, E, ?_, hyE⟩
  rw [RationalMap.transformDivisor_single] at hP
  cases h : RationalMap.transformPrimeDivisor ψ P with
  | none => rw [h] at hP; simp at hP
  | some E' =>
    rw [h] at hP
    by_cases hEE : E' = E
    · rw [hEE]
    · exfalso; apply hP
      simp [Finsupp.single_apply, hEE]

end Aux

section Core

/-- A weak log canonical model `ψ : X ⤏ Y` of `K_X + S + A + B` over `U`, with `Y` `ℚ`-factorial,
`B ∈ V` and `B ≥ 0`, all of whose exceptional prime divisors lie in `𝔈`, and which does not
contract every component of `S`, bundled with its target. -/
private structure GoodModel {X U : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) (sU : U ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (π : X ⟶ U) (n : ℕ) (V : Set (Mori.RDivisor X)) (S : Finset (Mori.PrimeDivisor X))
    (A : Mori.QDivisor X) (𝔈 : Finset (Mori.PrimeDivisor X)) where
  Y : Scheme.{0}
  sY : Y ⟶ Spec (.of ℂ)
  [lnY : IsLocallyNoetherian Y]
  [nY : IsNormal Y]
  πY : Y ⟶ U
  ψ : X.RationalMap Y
  K : Mori.Divisor X
  B : Mori.RDivisor X
  hYU : πY ≫ sU = sY
  hq : Fourfold.IsQFactorial sY
  hBV : B ∈ V
  hB0 : 0 ≤ B
  hwlc : BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY (n + 1) K
    (∑ P ∈ S, Finsupp.single P (1 : ℝ) + Mori.QDivisor.toRDivisor A + B) ψ
  hexc : ∀ P : Mori.PrimeDivisor X,
    Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ 𝔈
  hnc : ∃ P ∈ S, Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) ≠ 0

attribute [local instance] GoodModel.lnY GoodModel.nY

namespace GoodModel

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {n : ℕ} {V : Set (Mori.RDivisor X)} {S : Finset (Mori.PrimeDivisor X)}
  {A : Mori.QDivisor X} {𝔈 : Finset (Mori.PrimeDivisor X)}
  (g : GoodModel sX sU π n V S A 𝔈)

private theorem isVariety : AlgebraicGeometry.IsVariety ℂ g.sY :=
  g.hwlc.isQuasiProjectiveVariety_target.toIsVariety

private theorem isIntegral : IsIntegral g.Y := g.isVariety.toIsIntegral

private theorem isSeparated : g.Y.IsSeparated := isSeparated_of_isVariety g.isVariety

/-- The set of exceptional prime divisors of `ψ`. -/
private noncomputable def exc : Finset (Mori.PrimeDivisor X) := by
  classical
  exact 𝔈.filter fun P => Mori.RationalMap.transformDivisor g.ψ (Finsupp.single P (1 : ℝ)) = 0

private theorem mem_exc_iff (P : Mori.PrimeDivisor X) :
    P ∈ g.exc ↔ Mori.RationalMap.transformDivisor g.ψ (Finsupp.single P (1 : ℝ)) = 0 := by
  classical
  unfold exc
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨g.hexc P h, h⟩⟩

private theorem exc_subset : g.exc ⊆ 𝔈 := fun _ hP => by
  classical
  unfold exc at hP
  exact (Finset.mem_filter.1 hP).1

private theorem exists_transformPrimeDivisor_of_notMem_exc {P : Mori.PrimeDivisor X} (h : P ∉ g.exc) :
    ∃ E : Mori.PrimeDivisor g.Y, Mori.RationalMap.transformPrimeDivisor g.ψ P = some E := by
  rw [g.mem_exc_iff] at h
  cases hP : Mori.RationalMap.transformPrimeDivisor g.ψ P with
  | none => exact absurd (Mori.RationalMap.transformDivisor_single_of_eq_none hP _) h
  | some E => exact ⟨E, rfl⟩

private theorem notMem_exc_of_transformPrimeDivisor_eq_some {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor g.Y} (h : Mori.RationalMap.transformPrimeDivisor g.ψ P = some E) :
    P ∉ g.exc := by
  rw [g.mem_exc_iff, Mori.RationalMap.transformDivisor_single_of_eq_some h]
  exact fun h0 => by simpa using congrArg (fun D : Mori.RDivisor g.Y => D E) h0

end GoodModel

open MMP.Mori MMP.Flips in
/-- If `BCHM.FinitenessOfModels n` holds, then for every effective `π`-ample `ℚ`-Cartier
`ℚ`-divisor `A` there are finitely many birational contractions `φᵢ : X ⤏ Yᵢ` over `U` such that,
for every weak log canonical model `ψ` of `K_X + S + A + B` over `U` as in
`BCHM.SpecialFiniteness (n + 1)`, some `ψ ∘ φᵢ⁻¹` restricts to an isomorphism from an open
neighbourhood of `Supp φᵢ_* S` onto an open neighbourhood of `Supp ψ_* S`. -/
private theorem exists_list_of_isRelativelyAmple {n : ℕ} (hE : FinitenessOfModels n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hUn : Mori.IsNormalVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hXq : Fourfold.IsQFactorial sX)
    (hdim : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞))
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {S : Finset (Mori.PrimeDivisor X)} {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀)
    (hSΔ₀ : ∑ P ∈ S, Finsupp.single P (1 : ℝ) ≤ Δ₀) (𝔈 : Finset (Mori.PrimeDivisor X))
    {A : QDivisor X} (hA₀ : A.IsEffective) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A)) :
    ∃ (N : ℕ) (Y : Fin N → Scheme.{0}) (πY : ∀ i, Y i ⟶ U) (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, BCHM.RationalMap.IsBirationalContractionOver π (πY i) (φ i) ∧
        Mori.IsNormalVariety ℂ (πY i ≫ sU)) ∧
      ∀ (Y' : Scheme.{0}) (sY : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
        (πY' : Y' ⟶ U) (ψ : X.RationalMap Y') (K : Divisor X) (B : RDivisor X),
        πY' ≫ sU = sY → Fourfold.IsQFactorial sY → B ∈ V → 0 ≤ B →
        BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' (n + 1) K
          (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + B) ψ →
        (∀ P : Mori.PrimeDivisor X,
          Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ 𝔈) →
        (∃ P ∈ S, Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) ≠ 0) →
        ∃ (i : Fin N) (Oi : (Y i).Opens) (O : Y'.Opens) (ι : Oi.toScheme ≅ O.toScheme),
          ((Mori.RationalMap.transformDivisor (φ i)
              (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set (Y i)) ⊆ Oi ∧
          ((Mori.RationalMap.transformDivisor ψ
              (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set Y') ⊆ O ∧
          ∃ (g : X.PartialMap (Y i)) (a : g.domain.toScheme ⟶ Oi.toScheme),
            g.toRationalMap = φ i ∧ a ≫ Oi.ι = g.hom ∧
            (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O.ι)).toRationalMap =
              ψ := by
  classical
  obtain ⟨U₁, ι, π₁, hn₁, hp₁, hπ₁ι, hsurj, hπ₁p, hsepι, hlift, hcan⟩ := exists_normal_base hUp hπ
  haveI := hsepι
  haveI := hsurj
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI hUsep : U.IsSeparated := isSeparated_of_isVariety hUv
  haveI hU₁v : AlgebraicGeometry.IsVariety ℂ (ι ≫ sU) := hp₁.toIsVariety
  haveI hU₁sep : U₁.IsSeparated := isSeparated_of_isVariety hU₁v
  have hπ₁sU : π₁ ≫ (ι ≫ sU) = sX := by rw [← Category.assoc, hπ₁ι, hπU]
  have hAπ₁ : IsRelativelyAmple π₁ (QDivisor.toRDivisor A) := by
    obtain ⟨m, r, L, hm, hr, hL, hD⟩ := hAπ
    refine ⟨m, r, L, hm, hr, fun j => ?_, hD⟩
    exact Flips.IsRelativelyAmpleCartier.of_comp π₁ ι (by rw [hπ₁ι]; exact hL j)
  have hE' : FinitenessOfModels (n + 1 - 1) := by simpa using hE
  have key : ∀ (𝔉 : Finset (Mori.PrimeDivisor X)) (T : Mori.PrimeDivisor X),
      ∃ (k : ℕ) (Y : Fin k → Scheme.{0}) (sY : ∀ j, Y j ⟶ Spec (.of ℂ))
        (_ : ∀ j, IsLocallyNoetherian (Y j)) (_ : ∀ j, IsNormal (Y j)) (_ : ∀ j, Nonempty (Y j))
        (πY : ∀ j, Y j ⟶ U₁) (φ : ∀ j, X.RationalMap (Y j)) (_ : ∀ j, (φ j).IsDominant),
        T ∈ S → T ∉ 𝔉 →
        (∀ j, BCHM.RationalMap.IsInSpecialFamily sX (sY j) (ι ≫ sU) π₁ (πY j) V S A
            (↑𝔉 : Set (Mori.PrimeDivisor X)) (φ j)) ∧
        ∀ (Y' : Scheme.{0}) (sY' : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
          (πY' : Y' ⟶ U₁) (φ' : X.RationalMap Y'),
          BCHM.RationalMap.IsInSpecialFamily sX sY' (ι ≫ sU) π₁ πY' V S A
            (↑𝔉 : Set (Mori.PrimeDivisor X)) φ' →
          ∃ (j : Fin k) (Tj : Mori.PrimeDivisor (Y j)) (χ : (Y j).RationalMap Y'),
            Mori.RationalMap.transformPrimeDivisor (φ j) T = some Tj ∧ (φ j).comp χ = φ' ∧
            Mori.RationalMap.IsIsoNear χ Tj.support := by
    intro 𝔉 T
    by_cases h : T ∈ S ∧ T ∉ 𝔉
    · obtain ⟨k, Y, sY, hln, hnY, hne, πY, φ, hdom, hmem, hall⟩ :=
        FinitenessOfModels.exists_isIsoNear_of_isInSpecialFamily (n := n + 1) (by omega) hE'
          hn₁ hp₁ hXq hdim hπ₁p hπ₁sU hV h.1 hΔ₀ hSΔ₀ 𝔉.finite_toSet h.2 hA₀ hAq hAπ₁
      exact ⟨k, Y, sY, hln, hnY, hne, πY, φ, hdom, fun _ _ => ⟨hmem, hall⟩⟩
    · exact ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun hT hT𝔉 => absurd ⟨hT, hT𝔉⟩ h⟩
  choose k Y sY hln hnY hne πY φ hdom hspec using key
  haveI := hln
  haveI := hnY
  haveI := hne
  haveI := hdom
  have hπY₁ : ∀ g : GoodModel sX sU π n V S A 𝔈, ∃ πY₁ : g.Y ⟶ U₁, πY₁ ≫ ι = g.πY := by
    intro g
    haveI := g.isIntegral
    refine hlift g.Y g.πY ?_
    exact closure_range_eq_of_isOver
      g.hwlc.isNonPositive.isBirationalContractionOver.isBirational
      g.hwlc.isNonPositive.isBirationalContractionOver.isOver
  choose πY₁ hπY₁c using hπY₁
  have hproj₁ : ∀ g : GoodModel sX sU π n V S A 𝔈, IsGrothendieckProjective (πY₁ g) := fun g => by
    refine IsProjective.of_comp (πY₁ g) ι ?_
    rw [hπY₁c g]
    exact g.hwlc.isNonPositive.isBirationalContractionOver.isGrothendieckProjective_target
  have hwlc₁ : ∀ g : GoodModel sX sU π n V S A 𝔈,
      BCHM.RationalMap.IsWeakLogCanonicalModel sX g.sY π₁ (πY₁ g) (n + 1) g.K
        (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + g.B) g.ψ := fun g => by
    have h : BCHM.RationalMap.IsWeakLogCanonicalModel sX g.sY (π₁ ≫ ι) (πY₁ g ≫ ι) (n + 1) g.K
        (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + g.B) g.ψ := by
      rw [hπ₁ι, hπY₁c g]; exact g.hwlc
    exact isWeakLogCanonicalModel_of_comp hπ₁p (hproj₁ g)
      (fun W _ g₁ g₂ h' hd => hcan W g₁ g₂ h' (by rw [hd, hπ₁ι])) h
  have hmem₁ : ∀ g : GoodModel sX sU π n V S A 𝔈,
      BCHM.RationalMap.IsInSpecialFamily sX g.sY (ι ≫ sU) π₁ (πY₁ g) V S A
        (↑g.exc : Set (Mori.PrimeDivisor X)) g.ψ := fun g =>
    ⟨by rw [← Category.assoc, hπY₁c g, g.hYU], g.hq,
      fun P => by rw [Finset.mem_coe, g.mem_exc_iff],
      ⟨n + 1, g.K, g.B, g.hBV, g.hB0, hwlc₁ g⟩⟩
  set M : ℕ := (𝔈.powerset ×ˢ S).sup (fun p => k p.1 p.2) with hM
  have hkM : ∀ (𝔉 : Finset (Mori.PrimeDivisor X)) (T : Mori.PrimeDivisor X), 𝔉 ⊆ 𝔈 → T ∈ S →
      k 𝔉 T ≤ M := fun 𝔉 T h𝔉 hT => by
    have hmem : (𝔉, T) ∈ 𝔈.powerset ×ˢ S :=
      Finset.mem_product.2 ⟨Finset.mem_powerset.2 h𝔉, hT⟩
    exact Finset.le_sup (f := fun p : Finset (Mori.PrimeDivisor X) × Mori.PrimeDivisor X =>
      k p.1 p.2) hmem
  have hworks : ∀ (g : GoodModel sX sU π n V S A 𝔈) (T : ↥S), ∃ l : Fin (M + 1),
      T.1 ∉ g.exc → ∃ (j : Fin (k g.exc T.1)), (l : ℕ) = j ∧
        ∃ (Tj : Mori.PrimeDivisor (Y g.exc T.1 j)) (χ : (Y g.exc T.1 j).RationalMap g.Y),
          Mori.RationalMap.transformPrimeDivisor (φ g.exc T.1 j) T.1 = some Tj ∧
          (φ g.exc T.1 j).comp χ = g.ψ ∧ Mori.RationalMap.IsIsoNear χ Tj.support := by
    intro g T
    by_cases hT : T.1 ∉ g.exc
    · haveI := g.isIntegral
      obtain ⟨j, Tj, χ, h1, h2, h3⟩ := (hspec g.exc T.1 T.2 hT).2 g.Y g.sY (πY₁ g) g.ψ (hmem₁ g)
      have hjM := hkM g.exc T.1 g.exc_subset T.2
      have hj := j.2
      exact ⟨⟨j, by omega⟩, fun _ => ⟨j, rfl, Tj, χ, h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose l hl using hworks
  have hdata : ∀ (𝔉 : Finset (Mori.PrimeDivisor X)) (g : GoodModel sX sU π n V S A 𝔈),
      g.exc = 𝔉 → ∀ (T : ↥S), T.1 ∉ 𝔉 → ∃ (j : Fin (k 𝔉 T.1)), (l g T : ℕ) = j ∧
        ∃ (Tj : Mori.PrimeDivisor (Y 𝔉 T.1 j)) (χ : (Y 𝔉 T.1 j).RationalMap g.Y),
          Mori.RationalMap.transformPrimeDivisor (φ 𝔉 T.1 j) T.1 = some Tj ∧
          (φ 𝔉 T.1 j).comp χ = g.ψ ∧ Mori.RationalMap.IsIsoNear χ Tj.support := by
    intro 𝔉 g h𝔉
    subst h𝔉
    intro T hT
    exact hl g T hT
  let ty : GoodModel sX sU π n V S A 𝔈 → (↥𝔈.powerset × (↥S → Fin (M + 1))) := fun g =>
    (⟨g.exc, Finset.mem_powerset.2 g.exc_subset⟩, fun T => l g T)
  haveI : Finite (Set.range ty) := (Set.toFinite (Set.range ty)).to_subtype
  let e : Set.range ty ≃ Fin (Nat.card (Set.range ty)) := Finite.equivFin _
  let rep : Fin (Nat.card (Set.range ty)) → GoodModel sX sU π n V S A 𝔈 := fun i =>
    Classical.choose (e.symm i).2
  have hrep : ∀ i, ty (rep i) = (e.symm i).1 := fun i => Classical.choose_spec (e.symm i).2
  refine ⟨Nat.card (Set.range ty), fun i => (rep i).Y, fun i => (rep i).πY, fun i => (rep i).ψ,
    fun i => ⟨(rep i).hwlc.isNonPositive.isBirationalContractionOver, ?_⟩, ?_⟩
  · rw [(rep i).hYU]; exact (rep i).hq.1
  intro Y' sY' _ _ πY' ψ K B hYU' hq' hBV' hB0' hwlc' hexc' hnc'
  let g : GoodModel sX sU π n V S A 𝔈 :=
    { Y := Y', sY := sY', πY := πY', ψ := ψ, K := K, B := B, hYU := hYU', hq := hq', hBV := hBV',
      hB0 := hB0', hwlc := hwlc', hexc := hexc', hnc := hnc' }
  let i : Fin (Nat.card (Set.range ty)) := e ⟨ty g, ⟨g, rfl⟩⟩
  let r : GoodModel sX sU π n V S A 𝔈 := rep i
  have hr : ty r = ty g := by
    have := hrep i
    rw [e.symm_apply_apply] at this
    exact this
  have hexc_eq : r.exc = g.exc := congrArg (fun t => (t.1 : Finset (Mori.PrimeDivisor X))) hr
  have hl_eq : ∀ T : ↥S, l r T = l g T := fun T => congrFun (congrArg Prod.snd hr) T
  haveI := g.isIntegral
  haveI := r.isIntegral
  haveI := g.isSeparated
  haveI := r.isSeparated
  have hφr : BCHM.RationalMap.IsBirationalContractionOver π₁ (πY₁ r) r.ψ :=
    (hwlc₁ r).isNonPositive.isBirationalContractionOver
  have hφg : BCHM.RationalMap.IsBirationalContractionOver π₁ (πY₁ g) g.ψ :=
    (hwlc₁ g).isNonPositive.isBirationalContractionOver
  haveI : r.ψ.IsDominant := isDominant_of_isBirational hφr.isBirational
  obtain ⟨χ, hχ⟩ := exists_comp_eq hφr.isBirational g.ψ
  have hper : ∀ T : {T : ↥S // T.1 ∉ g.exc}, ∃ T₁ : Mori.PrimeDivisor r.Y,
      Mori.RationalMap.transformPrimeDivisor r.ψ T.1.1 = some T₁ ∧
      Mori.RationalMap.IsIsoNear χ T₁.support := by
    rintro ⟨T, hT⟩
    obtain ⟨jg, hjg, Tjg, χg, h1g, h2g, h3g⟩ := hdata g.exc g rfl T hT
    obtain ⟨jr, hjr, Tjr, χr, h1r, h2r, h3r⟩ := hdata g.exc r hexc_eq T hT
    have hj : jr = jg := Fin.ext (by rw [← hjr, ← hjg, hl_eq])
    subst hj
    have hTj : Tjr = Tjg := Option.some.inj (h1r.symm.trans h1g)
    subst hTj
    obtain ⟨T₁, hT₁⟩ := r.exists_transformPrimeDivisor_of_notMem_exc
      (by rw [hexc_eq]; exact hT)
    refine ⟨T₁, hT₁, ?_⟩
    have hfam := (hspec g.exc T.1 T.2 hT).1 jr
    haveI : IsIntegral (Y g.exc T.1 jr) := hfam.isQFactorial_target.1.1.toIsIntegral
    have hφ₀ : BCHM.RationalMap.IsBirationalContractionOver π₁ (πY g.exc T.1 jr)
        (φ g.exc T.1 jr) := by
      obtain ⟨_, K', B', _, _, hw⟩ := hfam.exists_isWeakLogCanonicalModel
      exact hw.isNonPositive.isBirationalContractionOver
    exact BCHM.RationalMap.isIsoNear_support_of_comp_eq hφ₀ hφr h1r hT₁ h2r h2g hχ h3r h3g
  choose T₁ hT₁ hiso using hper
  obtain ⟨O₁, O₂, hsub, ι', g', hg', hO, hι'⟩ :=
    Mori.RationalMap.IsIsoNear.iUnion (φ := χ)
      (Z := fun T => ((T₁ T).support : Set r.Y)) hiso
  obtain ⟨P, hPS, hP0⟩ := g.hnc
  have hPg : P ∉ g.exc := by rw [g.mem_exc_iff]; exact hP0
  have hηmem : (T₁ ⟨⟨P, hPS⟩, hPg⟩).genericPoint ∈ ((T₁ ⟨⟨P, hPS⟩, hPg⟩).support : Set r.Y) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hsubO : ∀ T, ((T₁ T).support : Set r.Y) ⊆ O₁ := fun T x hx =>
    hsub (Set.mem_iUnion.2 ⟨T, hx⟩)
  have hne : (O₁ : Set r.Y).Nonempty := ⟨_, hsubO _ hηmem⟩
  obtain ⟨g₀, a, h1, h2, h3⟩ := exists_partialMap_of_isIsoNear hχ hne ι' g' hg' hO hι'
  refine ⟨i, O₁, O₂, ι', ?_, ?_, g₀, a, h1, h2, h3⟩
  · intro y hy
    obtain ⟨P, hPS, E, hE, hyE⟩ := exists_of_mem_supp_transformDivisor_sum r.ψ S hy
    have hPr : P ∉ r.exc := r.notMem_exc_of_transformPrimeDivisor_eq_some hE
    have hPg : P ∉ g.exc := by rw [← hexc_eq]; exact hPr
    have hEq : E = T₁ ⟨⟨P, hPS⟩, hPg⟩ := Option.some.inj (hE.symm.trans (hT₁ ⟨⟨P, hPS⟩, hPg⟩))
    subst hEq
    exact hsubO _ hyE
  · intro y hy
    obtain ⟨P, hPS, E, hE, hyE⟩ := exists_of_mem_supp_transformDivisor_sum g.ψ S hy
    have hPg : P ∉ g.exc := g.notMem_exc_of_transformPrimeDivisor_eq_some hE
    have himg := BCHM.RationalMap.IsBirationalContractionOver.image_support_eq_of_restrict_eq_iso
      hφr hφg (hT₁ ⟨⟨P, hPS⟩, hPg⟩) hE hχ (hsubO ⟨⟨P, hPS⟩, hPg⟩) ι' ⟨g', hg', hO, hι'⟩
    have hy' : y ∈ ((ι'.hom ≫ O₂.ι) '' (O₁.ι ⁻¹' ((T₁ ⟨⟨P, hPS⟩, hPg⟩).support : Set r.Y))) := by
      rw [himg]; exact hyE
    obtain ⟨z, -, rfl⟩ := hy'
    exact (ι'.hom z).2

end Core

section Ample

/-- A Cartier divisor with ample divisorial sheaf is ample over an affine base. -/
private theorem isRelativelyAmpleCartier_of_isAmple {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsAffine S] (f : X ⟶ S) {D : Mori.Divisor X}
    (hD : D.IsCartier)
    (hamp : haveI := hD.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X D.divisorialSheaf) :
    Flips.IsRelativelyAmpleCartier f D := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  refine ⟨hD, fun V hV => ?_⟩
  haveI : QuasiCompact f := quasiCompact_of_compactSpace f
  have hc : IsCompact (f ⁻¹' (V : Set S)) :=
    QuasiCompact.isCompact_preimage (f := f) V V.isOpen hV.isCompact
  haveI : IsIso (⊤ : X.Opens).ι := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
    (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hamp)
    (isCompact_iff_compactSpace.1 hc)

open MMP.Mori MMP.Flips in
/-- For a very ample Cartier divisor `H` and a nonzero section `σ` of `𝒪_X(H)`, the `ℚ`-divisor
`(1/m) (σ)₀` is effective, `ℚ`-Cartier and `π`-ample for every projective morphism `π`. -/
private theorem zeroDivisor_smul_properties {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X] (π : X ⟶ U) (m : ℕ)
    (hm : 1 ≤ m) {H : Divisor X} (hH : H.IsCartier)
    (hva : letI : X.Over (Spec (.of ℂ)) := ⟨sX⟩
      MMP.Intersection.IsVeryAmple ℂ H.divisorialSheaf)
    (σ : H.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    ((m : ℚ)⁻¹ • Divisor.toQDivisor (H.zeroDivisor σ hσ)).IsEffective ∧
      ((m : ℚ)⁻¹ • Divisor.toQDivisor (H.zeroDivisor σ hσ)).IsQCartier ∧
      IsRelativelyAmple π (QDivisor.toRDivisor
        ((m : ℚ)⁻¹ • Divisor.toQDivisor (H.zeroDivisor σ hσ))) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, H.zeroDivisor σ hσ = principalDivisor u + H :=
    ⟨_, Divisor.zeroDivisor_eq H σ hσ⟩
  have hZc : (H.zeroDivisor σ hσ).IsCartier := by
    rw [hu]; exact (Divisor.isCartier_principalDivisor u).add hH
  have hZ0 : 0 ≤ H.zeroDivisor σ hσ := Divisor.zeroDivisor_nonneg H σ hσ
  have hmpos : (0 : ℚ) < (m : ℚ)⁻¹ := by
    have : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  refine ⟨fun P => ?_, ?_, ?_⟩
  · simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
    exact mul_nonneg hmpos.le (by exact_mod_cast hZ0 P)
  · refine ⟨m, by exact_mod_cast (by omega : m ≠ 0), ?_⟩
    have : ((m : ℤ) • ((m : ℚ)⁻¹ • Divisor.toQDivisor (H.zeroDivisor σ hσ))) =
        Divisor.toQDivisor (H.zeroDivisor σ hσ) := by
      ext P
      simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      simp [hm']
    rw [this]
    exact QDivisor.isCartierDivisor_toQDivisor.mpr hZc
  · have hHamp : Flips.IsRelativelyAmpleCartier sX H :=
      Flips.isRelativelyAmpleCartier_of_isVeryAmple sX hH hva
    obtain ⟨hHc', hHa⟩ := hHamp
    haveI := hHc'.isInvertibleModule_divisorialSheaf
    have hHamp' : Stacks.Ample.IsAmple X H.divisorialSheaf :=
      Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hHa ⊤ (isAffineOpen_top _))
    haveI := hZc.isInvertibleModule_divisorialSheaf
    have hZamp : Stacks.Ample.IsAmple X (H.zeroDivisor σ hσ).divisorialSheaf :=
      (Stacks.RelativeVeryAmple.isAmple_congr _ _
        (Divisor.divisorialSheafMulIso (D := H) (D' := H.zeroDivisor σ hσ) u⁻¹ (fun E => by
          rw [hu, DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_inv]
          ring))).mp hHamp'
    have hZrel : Flips.IsRelativelyAmpleCartier π (H.zeroDivisor σ hσ) :=
      (isRelativelyAmpleCartier_of_isAmple sX hZc hZamp).of_spec π
    refine ⟨1, fun _ => ((m : ℝ)⁻¹), fun _ => H.zeroDivisor σ hσ, le_rfl, fun _ => ?_,
      fun _ => hZrel, ?_⟩
    · have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    · ext P
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
        Divisor.coeff_toQDivisor, smul_eq_mul]
      push_cast
      rfl

end Ample

/-- If finiteness of models (`BCHM.FinitenessOfModels`) holds in dimension `n`, then special
finiteness (`BCHM.SpecialFiniteness`) holds in dimension `n + 1`. -/
@[mmp "lem_bsl_a_to_b"]
public theorem specialFiniteness_succ {n : ℕ} (hE : FinitenessOfModels n) :
    SpecialFiniteness (n + 1) := by
  intro U sU hUp hUn X sX _ _ _ _ _ hXq hdim π hπ hπU V hV S Δ₀ hΔ₀ hSΔ₀ 𝔈
  intro m hm H hH hva
  letI : Module ℂ (H.divisorialSubmodule ⊤) :=
    Module.compHom _ (Mori.scalarsToGlobalSections ℂ sX)
  intro hfin
  letI : X.Over (Spec (.of ℂ)) := ⟨sX⟩
  obtain ⟨N, s, hcov⟩ := hva.exists_sections_cover
  haveI hinv := hH.isInvertibleModule_divisorialSheaf
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hi₀⟩ := hcov x₀
  have hs0 : (s i₀ : H.divisorialSubmodule ⊤) ≠ 0 := by
    intro h0
    rw [show s i₀ = 0 from h0, Stacks.Ample.nonvanishingLocus_zero] at hi₀
    exact hi₀
  haveI hnt : Nontrivial (H.divisorialSubmodule ⊤) := ⟨⟨s i₀, 0, hs0⟩⟩
  have hne : Nonempty (projectiveSpaceOfModule ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤))) := by
    haveI : Nontrivial (Module.Dual ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤))) := inferInstance
    obtain ⟨q⟩ : Nonempty (Projectivization ℂ
      (Module.Dual ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤)))) := inferInstance
    exact ⟨(ProjectiveSpaceOfModule.closedPointsEquivDual ℂ _ q).1⟩
  refine ⟨fun _ => ∅, fun _ => ⟨_root_.isClosed_empty, ?_⟩, ?_⟩
  · obtain ⟨p⟩ := hne
    intro h
    have h' : (∅ : Set (projectiveSpaceOfModule ℂ
      (Module.Dual ℂ (H.divisorialSubmodule ⊤)))) = Set.univ := h
    exact (h' ▸ Set.mem_univ p : p ∈ (∅ : Set _))
  · rintro p ⟨-, -⟩ hp σ hσ -
    obtain ⟨h0, hQ, hamp⟩ := zeroDivisor_smul_properties (sX := sX) π m hm hH hva σ hσ
    exact exists_list_of_isRelativelyAmple hE hUp hUn hXq hdim hπ hπU hV hΔ₀ hSΔ₀ 𝔈 h0 hQ hamp

end MMP.BCHM.FinitenessOfModels
