module
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.SncBaseNeighbourhood
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective

/-!
# Étale base change of a base modification

Let `(B, D_B)` be an SNC base over a field `k`, `π : B₁ ⟶ B` an étale morphism with `B₁` affine
and connected, and `β₀ : (B₀, D₀) ⟶ (B, D_B)` a base modification. Then the second projection
`B₀ ×_B B₁ ⟶ B₁` is a base modification `(B₀ ×_B B₁, D₀,₁) ⟶ (B₁, π⁻¹(D_B)_red)`, where `D₀,₁`
is the reduced preimage of `D₀` along the first projection `B₀ ×_B B₁ ⟶ B₀`.

The fibre product is smooth, being étale over `B₀`, and projective over the affine `B₁`; it is
irreducible since every irreducible component maps onto an open subset of `B₀` and so meets the
dense open part over which `β₀` is an isomorphism. The complement `B₀ ×_B B₁ ∖ D₀,₁` is the base
change of `B₀ ∖ D₀`, which maps isomorphically onto the open `π⁻¹(β₀(B₀ ∖ D₀))`.

## Main results

* `IsBaseModification.pullback_snd_of_etale`: the projection `B₀ ×_B B₁ ⟶ B₁` is a base
  modification `(B₀ ×_B B₁, D₀,₁) ⟶ (B₁, π⁻¹(D_B)_red)`.

## Implementation notes

The fibre product is `pullback β₀ π`, with structure morphism `pullback.snd β₀ π ≫ π ≫ sB`
over `k`, so that the projection is a `k`-morphism by definition. The reduced preimages are
`Mori.preimageDivisor`: `π⁻¹(D_B)_red = preimageDivisor π D_B.supp` and
`D₀,₁ = preimageDivisor (pullback.fst β₀ π) D₀.supp`. The base field `k` is arbitrary, matching
`IsBaseModification`; [AK00] works over `ℂ`.

## References

* [D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace EtaleBaseModificationAux

open TopologicalSpace

/-- Étale morphisms are open maps. -/
private theorem isOpenMap_of_etale' {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] : IsOpenMap f := by
  have : Flat f := inferInstance
  have : LocallyOfFinitePresentation f := inferInstance
  have : UniversallyOpen f := UniversallyOpen.of_flat f
  exact Scheme.Hom.isOpenMap f

/-- The support of a prime divisor is not the whole scheme. -/
private theorem primeDivisor_support_ne_univ {X : Scheme.{u}}
    (E : AlgebraicGeometry.PrimeDivisor X) :
    E.support ≠ Set.univ := by
  intro h
  have h1 := E.codimension_closureSingleton_genericPoint
  rw [codimension_eq_coheight] at h1
  have hmax : IsMax (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint) := by
    intro b _
    rw [← SetLike.coe_subset_coe]
    intro x _
    have : x ∈ E.support := by rw [h]; trivial
    rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
  rw [Order.coheight_eq_zero.mpr hmax] at h1
  exact zero_ne_one h1

/-- The generic point of an integral scheme is not in the support of a divisor. -/
private theorem genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X] (D : Mori.Divisor X) :
    genericPoint X ∉ (D.supp : Set X) := by
  intro h
  rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff] at h
  obtain ⟨E, -, hE⟩ := h
  apply primeDivisor_support_ne_univ E
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE ⊢
  have h2 : closure {genericPoint X} = Set.univ := genericPoint_spec X
  have h3 : closure {genericPoint X} ⊆ closure {E.genericPoint} :=
    closure_minimal (Set.singleton_subset_iff.mpr hE) isClosed_closure
  rw [h2] at h3
  exact Set.eq_univ_of_univ_subset h3

/-- The maximal irreducible subsets of a closed subset of a noetherian space are finitely many and
cover it. -/
private theorem finite_and_cover_maximal_irreducible {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {Z' : Set X} (hZ'c : IsClosed Z') :
    {T : Set X | Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T}.Finite ∧
      ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
        y ∈ T := by
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  refine ⟨hSfin.subset fun T hT => hmaxS T hT, ?_⟩
  intro y hy
  have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
  obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
  have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
  obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
  refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
  rintro T' ⟨hT'i, hT'Z⟩ htT'
  obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
  have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
  exact hT't'.trans this

/-- A prime divisor is a component of `preimageDivisor f Z` exactly when its support is a maximal
irreducible subset of `f⁻¹(Z)`, provided that there are finitely many such subsets. -/
private theorem coeff_preimageDivisor_ne_zero_iff {X B : Scheme.{u}} (f : X ⟶ B) (Z : Closeds B)
    (hfin : {T : Set X |
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) T}.Finite)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    (Mori.preimageDivisor f Z).coeff E ≠ 0 ↔
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support := by
  classical
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      {E | Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin' : {E : AlgebraicGeometry.PrimeDivisor X |
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hE) hinj hfin
  have hD : Mori.preimageDivisor f Z = ∑ E ∈ hfin'.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin'
  rw [hD, Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp [hfin'.mem_toFinset]

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((Mori.preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  have hZ'c : IsClosed (f.base ⁻¹' (Z : Set B)) := Z.isClosed.preimage f.continuous
  obtain ⟨hfin, hcover⟩ := finite_and_cover_maximal_irreducible hZ'c
  have hcoeff := coeff_preimageDivisor_ne_zero_iff f Z hfin
  ext y
  rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
  refine ⟨fun ⟨E, hE, hyE⟩ => ((hcoeff E).mp hE).1.2 hyE, fun hy => ?_⟩
  obtain ⟨T, hT, hyT⟩ := hcover y hy
  have hTc : IsClosed T := by
    have : closure T ⊆ T := hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
    exact closure_subset_iff_isClosed.mp this
  let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
  have hC : Order.coheight C = 1 := hcod C hT
  set e := irreducibleSetEquivPoints (α := X)
  have hCe : e.symm (e C) = C := e.symm_apply_apply C
  have hCη : (T : Set X) = closure {e C} := by
    have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
    rw [← this]; rfl
  have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
  · rw [hcoeff, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    exact hT
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    exact hyT

/-- The support of the divisorial part of the preimage of the boundary of an snc pair under a
dominant morphism from a compact, locally noetherian, integral scheme is the preimage of the
boundary. -/
private theorem supp_preimageDivisor_eq_preimage {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCPair sB DB) (f : X ⟶ B)
    [IsDominant f] [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] :
    ((Mori.preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : NoetherianSpace X := inferInstance
  refine supp_preimageDivisor_eq f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X)
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

/-- The two projections of a pullback agree after composing with the base morphisms. -/
private theorem pullback_condition_apply {B B₀ B₁ : Scheme.{u}} (β₀ : B₀ ⟶ B) (π : B₁ ⟶ B)
    (z : (pullback β₀ π : Scheme.{u})) :
    β₀ (pullback.fst β₀ π z) = π (pullback.snd β₀ π z) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

/-- If the restriction of `p` over an open `W` is an isomorphism and `W` is irreducible, then
`p⁻¹(W)` is irreducible. -/
private theorem isIrreducible_preimage_of_isIso_restrict {X Y : Scheme.{u}} (p : X ⟶ Y)
    (W : Y.Opens) [IsIso (p ∣_ W)] [IrreducibleSpace W.toScheme] :
    IsIrreducible (p ⁻¹' (W : Set Y)) := by
  let g : W.toScheme ⟶ X := inv (p ∣_ W) ≫ (p ⁻¹ᵁ W).ι
  have key : ∀ u : (p ⁻¹ᵁ W).toScheme, p ((p ⁻¹ᵁ W).ι u) = ((p ∣_ W) u).1 := by
    intro u
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    rfl
  have hrange : Set.range g = p ⁻¹' (W : Set Y) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      show p (g w) ∈ (W : Set Y)
      have : g w = (p ⁻¹ᵁ W).ι (inv (p ∣_ W) w) := rfl
      rw [this, key]
      exact ((p ∣_ W) (inv (p ∣_ W) w)).2
    · intro hz
      let u : (p ⁻¹ᵁ W).toScheme := ⟨z, hz⟩
      refine ⟨(p ∣_ W) u, ?_⟩
      have hinv : inv (p ∣_ W) ((p ∣_ W) u) = u := by
        rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
        rfl
      show (p ⁻¹ᵁ W).ι (inv (p ∣_ W) ((p ∣_ W) u)) = z
      rw [hinv]
      rfl
  have h1 := (IrreducibleSpace.isIrreducible_univ W.toScheme).image g.base
    g.base.hom.continuous.continuousOn
  rw [Set.image_univ] at h1
  exact hrange ▸ h1

/-- The base change of a morphism that is an isomorphism over a dense open `V`, along an étale
morphism from an irreducible scheme, is irreducible, provided that it is not empty over `V`. -/
private theorem irreducibleSpace_pullback {B B₀ B₁ : Scheme.{u}} (β₀ : B₀ ⟶ B) (π : B₁ ⟶ B)
    [Etale π] [IrreducibleSpace B₀] [IrreducibleSpace B₁] (V : B.Opens)
    (hbir : Mori.IsBiregular (pullback.snd β₀ π) (π ⁻¹ᵁ V))
    (x₀ : B₀) (y₁ : B₁) (hxy : β₀ x₀ = π y₁) (hx₀ : β₀ x₀ ∈ V) :
    IrreducibleSpace (pullback β₀ π : Scheme.{u}) := by
  have hfstopen : IsOpenMap (pullback.fst β₀ π) := isOpenMap_of_etale' _
  obtain ⟨z₀, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := β₀) (g := π) x₀ y₁ hxy
  have hβV : Dense (β₀ ⁻¹' (V : Set B)) :=
    (V.isOpen.preimage β₀.continuous).dense ⟨x₀, hx₀⟩
  have hOdense : Dense (pullback.snd β₀ π ⁻¹' (π ⁻¹' (V : Set B))) := by
    have : pullback.snd β₀ π ⁻¹' (π ⁻¹' (V : Set B)) =
        pullback.fst β₀ π ⁻¹' (β₀ ⁻¹' (V : Set B)) := by
      ext z
      simp only [Set.mem_preimage]
      rw [pullback_condition_apply β₀ π z]
    rw [this]
    exact hβV.preimage hfstopen
  haveI hiso : IsIso (pullback.snd β₀ π ∣_ (π ⁻¹ᵁ V)) := hbir
  set W : B₁.Opens := π ⁻¹ᵁ V
  have hWne : (W : Set B₁).Nonempty := ⟨y₁, show π y₁ ∈ V by rw [← hxy]; exact hx₀⟩
  haveI : IrreducibleSpace W.toScheme := by
    have : IsIrreducible (W : Set B₁) :=
      ⟨hWne, (IrreducibleSpace.isIrreducible_univ B₁).2.open_subset W.isOpen (Set.subset_univ _)⟩
    exact Subtype.irreducibleSpace this
  have hOirr : IsIrreducible (pullback.snd β₀ π ⁻¹' (π ⁻¹' (V : Set B))) :=
    isIrreducible_preimage_of_isIso_restrict (pullback.snd β₀ π) W
  have hPirr : IsIrreducible (Set.univ : Set (pullback β₀ π : Scheme.{u})) := by
    rw [← hOdense.closure_eq]
    exact hOirr.closure
  exact @IrreducibleSpace.mk _ _ ⟨hPirr.2⟩ ⟨z₀⟩

/-- The base change of a projective morphism along a morphism to an affine scheme is
projective. -/
private theorem isProjective_pullback_snd {B B₀ B₁ : Scheme.{u}} (β₀ : B₀ ⟶ B) (π : B₁ ⟶ B)
    [IsAffine B₁] (h : IsProjective β₀) : IsProjective (pullback.snd β₀ π) := by
  have h2 : IsProjective (pullbackSymmetry β₀ π).hom :=
    Stacks.FiniteMorphismProjective.isProjective_of_isFinite _
  have h3 := IsProjective.comp h2 (IsProjective.pullback_fst π h)
  rwa [pullbackSymmetry_hom_comp_fst] at h3

/-- The base change of a base modification along an étale morphism from an irreducible scheme has
dominant first factor, integral source, and is biregular over the preimage of the open image of
the complement of the boundary. -/
private theorem isDominant_and_isIntegral_and_isBiregular_pullback {k : Type u} [Field k]
    {B B₀ B₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s₀ : B₀ ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {β₀ : B₀ ⟶ B}
    (hβ : IsBaseModification sB s₀ DB D₀ β₀) (π : B₁ ⟶ B) [Etale π]
    [AlgebraicGeometry.IsVariety k (π ≫ sB)] :
    IsDominant β₀ ∧ AlgebraicGeometry.IsIntegral (pullback β₀ π : Scheme.{u}) ∧
      Mori.IsBiregular (pullback.snd β₀ π)
        (π ⁻¹ᵁ (⟨β₀ '' (D₀.supp : Set B₀)ᶜ, hβ.isOpen_image_compl_supp⟩ : B.Opens)) := by
  haveI : AlgebraicGeometry.IsVariety k sB := hβ.isSNCBase.isVariety
  haveI : AlgebraicGeometry.IsVariety k s₀ := hβ.isSNCBase_source.isVariety
  have hπopen : IsOpenMap π := isOpenMap_of_etale' π
  set V : B.Opens := ⟨β₀ '' (D₀.supp : Set B₀)ᶜ, hβ.isOpen_image_compl_supp⟩
  have hη₀ : genericPoint B₀ ∈ ((D₀.supp : Set B₀)ᶜ) := genericPoint_notMem_supp D₀
  have hVne : (V : Set B).Nonempty := ⟨_, genericPoint B₀, hη₀, rfl⟩
  have hVdense : Dense (V : Set B) := V.isOpen.dense hVne
  haveI : IsDominant β₀ := ⟨hVdense.mono (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)⟩
  obtain ⟨b, ⟨y₁, hy₁⟩, x₀, hx₀, hx₀eq⟩ := hVdense.inter_open_nonempty (Set.range π)
    hπopen.isOpen_range (Set.range_nonempty π)
  have hbir : Mori.IsBiregular (pullback.snd β₀ π) (π ⁻¹ᵁ V) :=
    Helpers_lem_tsr_etale_divisor_lift.isBiregular_preimage_of_isPullback
      (IsPullback.of_hasPullback β₀ π).flip hβ.isBiregular
  haveI : IrreducibleSpace (pullback β₀ π : Scheme.{u}) :=
    irreducibleSpace_pullback β₀ π V hbir x₀ y₁ (hx₀eq.trans hy₁.symm) ⟨x₀, hx₀, rfl⟩
  haveI : IsReduced (pullback β₀ π) :=
    _root_.AlgebraicGeometry.isReduced_of_etale (pullback.fst β₀ π)
  exact ⟨inferInstance, isIntegral_of_irreducibleSpace_of_isReduced _, hbir⟩

/-- The image of the complement of `fst⁻¹(S)` under the second projection of a pullback is the
preimage of the image of the complement of `S`. -/
private theorem image_snd_compl_eq {B B₀ B₁ : Scheme.{u}} (β₀ : B₀ ⟶ B) (π : B₁ ⟶ B)
    (S : Set B₀) (T : Set (pullback β₀ π : Scheme.{u}))
    (hT : T = (pullback.fst β₀ π).base ⁻¹' S) :
    pullback.snd β₀ π '' Tᶜ = π ⁻¹' (β₀ '' Sᶜ) := by
  subst hT
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : pullback.fst β₀ π z ∈ Sᶜ := hz
    show π (pullback.snd β₀ π z) ∈ β₀ '' Sᶜ
    rw [← pullback_condition_apply β₀ π z]
    exact ⟨_, hz', rfl⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := β₀) (g := π) x y hxy
    refine ⟨z, ?_, hz2⟩
    show pullback.fst β₀ π z ∈ Sᶜ
    rw [hz1]
    exact hx

/-- The source of the base change of a base modification along an étale morphism with affine source
is an SNC base with boundary `D₀,₁`, whose support is the preimage of the support of `D₀`. -/
private theorem isSNCBase_pullback_snd_and_supp_eq {k : Type u} [Field k]
    {B B₀ B₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s₀ : B₀ ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {β₀ : B₀ ⟶ B}
    (hβ : IsBaseModification sB s₀ DB D₀ β₀) (π : B₁ ⟶ B) [Etale π] [IsAffine B₁]
    (hB₁ : IsSNCBase (π ≫ sB) (Mori.preimageDivisor π DB.supp))
    [AlgebraicGeometry.IsIntegral (pullback β₀ π : Scheme.{u})] :
    IsSNCBase (pullback.snd β₀ π ≫ π ≫ sB)
        (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp) ∧
      ((Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp).supp :
        Set (pullback β₀ π : Scheme.{u})) = (pullback.fst β₀ π).base ⁻¹' (D₀.supp : Set B₀) := by
  classical
  have hB₀ := hβ.isSNCBase_source
  haveI : AlgebraicGeometry.IsVariety k s₀ := hB₀.isVariety
  haveI hvarB₁ : AlgebraicGeometry.IsVariety k (π ≫ sB) := hB₁.isVariety
  have hs : pullback.snd β₀ π ≫ π ≫ sB = pullback.fst β₀ π ≫ s₀ := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, hβ.comp_eq]
  have hprojsnd : IsGrothendieckProjective (pullback.snd β₀ π) :=
    isProjective_pullback_snd β₀ π hβ.isGrothendieckProjective
  haveI hsnd : IsProper (pullback.snd β₀ π) := hprojsnd.isProper
  haveI : IsProper β₀ := hβ.isGrothendieckProjective.isProper
  haveI : LocallyOfFiniteType (pullback.snd β₀ π ≫ π ≫ sB) := by
    rw [hs]
    infer_instance
  haveI : IsSeparated (pullback.snd β₀ π ≫ π ≫ sB) :=
    MorphismProperty.comp_mem @IsSeparated _ _ hsnd.toIsSeparated hvarB₁.toIsSeparated
  haveI : QuasiCompact (pullback.snd β₀ π ≫ π ≫ sB) :=
    MorphismProperty.comp_mem @QuasiCompact _ _ (inferInstance : QuasiCompact (pullback.snd β₀ π))
      hvarB₁.toQuasiCompact
  haveI hvarP : AlgebraicGeometry.IsVariety k (pullback.snd β₀ π ≫ π ≫ sB) := {}
  haveI : IsLocallyNoetherian (pullback β₀ π : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd β₀ π ≫ π ≫ sB)
  haveI : CompactSpace (pullback β₀ π : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd β₀ π)
  haveI : IsDominant (pullback.fst β₀ π) :=
    ⟨((isOpenMap_of_etale' (pullback.fst β₀ π)).isOpen_range).dense (Set.range_nonempty _)⟩
  have hsmsnc := isSmoothScheme_and_isSNCDivisor_preimageDivisor_of_etale hB₀.isSmoothScheme
    hB₀.isSNCDivisor (pullback.fst β₀ π)
  rw [← hs] at hsmsnc
  have hqpP : Mori.IsQuasiProjectiveVariety k (pullback.snd β₀ π ≫ π ≫ sB) :=
    (isQuasiProjectiveVariety_iff k _).2 ⟨hvarP, IsQuasiProjective.comp _ _
      (isQuasiProjective_of_isProjective hprojsnd)
      ((isQuasiProjectiveVariety_iff k _).1 hB₁.isQuasiProjectiveVariety).2⟩
  exact ⟨⟨⟨hvarP, hsmsnc.1, hsmsnc.2⟩, hqpP⟩,
    supp_preimageDivisor_eq_preimage hB₀.toIsSNCPair (pullback.fst β₀ π)⟩

end EtaleBaseModificationAux

open EtaleBaseModificationAux

/-- **Étale base change of a base modification.** If `β₀ : (B₀, D₀) ⟶ (B, D_B)` is a base
modification and `π : B₁ ⟶ B` is étale with `B₁` affine and connected, then the projection
`B₀ ×_B B₁ ⟶ B₁` is a base modification `(B₀ ×_B B₁, D₀,₁) ⟶ (B₁, π⁻¹(D_B)_red)`, where `D₀,₁`
is the reduced preimage of `D₀`. -/
@[mmp "lem_tzn1_or_etale_base_modification_base"]
public theorem IsBaseModification.pullback_snd_of_etale {k : Type u} [Field k]
    {B B₀ B₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s₀ : B₀ ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {β₀ : B₀ ⟶ B}
    (hβ : IsBaseModification sB s₀ DB D₀ β₀)
    (π : B₁ ⟶ B) [Etale π] [IsAffine B₁] [ConnectedSpace B₁] :
    IsBaseModification (π ≫ sB) (pullback.snd β₀ π ≫ π ≫ sB)
      (Mori.preimageDivisor π DB.supp) (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp)
      (pullback.snd β₀ π) := by
  classical
  have hB := hβ.isSNCBase
  have hB₁ : IsSNCBase (π ≫ sB) (Mori.preimageDivisor π DB.supp) := IsSNCBase.of_etale hB π
  haveI : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : AlgebraicGeometry.IsVariety k s₀ := hβ.isSNCBase_source.isVariety
  haveI : AlgebraicGeometry.IsVariety k (π ≫ sB) := hB₁.isVariety
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sB)
  haveI : IsProper β₀ := hβ.isGrothendieckProjective.isProper
  have hπopen : IsOpenMap π := isOpenMap_of_etale' π
  set V : B.Opens := ⟨β₀ '' (D₀.supp : Set B₀)ᶜ, hβ.isOpen_image_compl_supp⟩
  have h₄ := isDominant_and_isIntegral_and_isBiregular_pullback hβ π
  haveI := h₄.1
  haveI := h₄.2.1
  have hbir : Mori.IsBiregular (pullback.snd β₀ π) (π ⁻¹ᵁ V) := h₄.2.2
  haveI : IsDominant π := ⟨(hπopen.isOpen_range).dense (Set.range_nonempty _)⟩
  obtain ⟨hB₀₁, hsuppf⟩ := isSNCBase_pullback_snd_and_supp_eq hβ π hB₁
  have hprojsnd : IsGrothendieckProjective (pullback.snd β₀ π) :=
    isProjective_pullback_snd β₀ π hβ.isGrothendieckProjective
  have himg : pullback.snd β₀ π '' ((Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp).supp :
      Set (pullback β₀ π : Scheme.{u}))ᶜ = π ⁻¹' (V : Set B) :=
    image_snd_compl_eq β₀ π (D₀.supp : Set B₀) _ hsuppf
  have hopen : IsOpen (pullback.snd β₀ π '' ((Mori.preimageDivisor (pullback.fst β₀ π)
      D₀.supp).supp : Set (pullback β₀ π : Scheme.{u}))ᶜ) := by
    rw [himg]
    exact (π ⁻¹ᵁ V).isOpen
  refine ⟨hB₁, hB₀₁, rfl, hprojsnd,
    Helpers_lem_tsr_etale_divisor_lift.isBirationalMorphism_pullback_snd β₀
      hβ.isBirationalMorphism π, ?_, hopen, ?_⟩
  · intro z hz
    have hz' : pullback.snd β₀ π z ∈ ((Mori.preimageDivisor π DB.supp).supp : Set B₁) := hz
    rw [supp_preimageDivisor_eq_preimage hB.toIsSNCPair π] at hz'
    rw [hsuppf]
    apply hβ.preimage_supp_subset
    show β₀ (pullback.fst β₀ π z) ∈ (DB.supp : Set B)
    rw [pullback_condition_apply β₀ π z]
    exact hz'
  · have e : (⟨_, hopen⟩ : B₁.Opens) = π ⁻¹ᵁ V := TopologicalSpace.Opens.ext himg
    exact e ▸ hbir

end MMP
