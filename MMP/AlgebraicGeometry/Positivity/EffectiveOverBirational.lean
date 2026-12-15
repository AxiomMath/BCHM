module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# `ℝ`-Cartier divisors are effective over a projective birational base

Let `g : Y ⟶ X` be a projective birational morphism, with `Y` a normal variety and `X` projective
over a field `k`, and let `D` be an `ℝ`-Cartier divisor on `Y`. Then `D` is `ℝ`-linearly
equivalent over `X` to an effective `ℝ`-divisor: there is `D' ≥ 0` with `D ∼_{ℝ,X} D'`.

Writing `D = ∑ⱼ rⱼ Lⱼ` with `Lⱼ` Cartier and `rⱼ ≥ 0`, and fixing an ample divisor `A` on `X`,
the sheaf `g_* 𝒪_Y(Lⱼ)` is coherent and nonzero (its stalk at the generic point of `X` is the
function field of `Y`, as `g` is birational), so by Serre's theorem
`H⁰(Y, 𝒪_Y(Lⱼ + g^*(mA))) = H⁰(X, g_* 𝒪_Y(Lⱼ) ⊗ 𝒪_X(mA)) ≠ 0` for `m ≫ 0`. A nonzero section
`φⱼ` gives `Eⱼ = div(φⱼ) + Lⱼ + g^*(mA) ≥ 0` with `Lⱼ ∼_{ℝ,X} Eⱼ`, and `D' = ∑ⱼ rⱼ Eⱼ`.

## Main results

* `RDivisor.exists_nonneg_rLinearlyEquivalentOver_of_isBirationalMorphism`: an `ℝ`-Cartier divisor
  on `Y` is `ℝ`-linearly equivalent over `X` to an effective one.

## Implementation notes

Birkar, Cascini, Hacon and McKernan work over `ℂ`, with `X` and `Y` normal varieties. Any base
field `k` will do, and the normality of `X` is not used: `X` is only asked to be projective over
`k`, through its structure morphism `sX`, and `Y` is a normal variety over `k` through `g ≫ sX`.
Birationality cannot be dropped: over `X = Spec k` the conclusion would make every Cartier divisor
on a projective variety `ℝ`-linearly equivalent to an effective one. The instances
`IsLocallyNoetherian`, `CompactSpace` and `IsNormal` on `Y` are those under which
`RDivisor.RLinearlyEquivalentOver` is stated; they follow from the normal-variety hypothesis.
`ℝ`-Cartier divisors are `Flips.IsCartierCombination`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Flips

private theorem toRDivisor_eq_mapCoeffs' {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (D : Divisor Y) :
    Divisor.toRDivisor D = DivisorWithCoeffs.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero D := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

/-- A birational morphism restricts to an open immersion on a nonempty open subscheme. -/
private theorem exists_isOpenImmersion_of_isBirationalMorphism {X Y : Scheme.{u}} [Nonempty Y]
    {f : Y ⟶ X} (hf : IsBirationalMorphism f) :
    ∃ W : Y.Opens, (W : Set Y).Nonempty ∧ IsOpenImmersion (W.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW.nonempty, ?_⟩
  have : W.ι ≫ f = Y.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (Y.homOfLE (le_top : W ≤ ⊤) ≫ Y.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- A separated birational morphism of finite type onto a Noetherian scheme is an isomorphism
over an open neighbourhood of the image of the generic point. -/
private theorem exists_open_isIso_of_isBirationalMorphism {X Y : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    (hf : IsBirationalMorphism f) :
    ∃ V : X.Opens, f (genericPoint Y) ∈ V ∧ IsIso (f ∣_ V) := by
  haveI := hf.isDominant
  haveI : IrreducibleSpace X := by
    have h : IsIrreducible (Set.univ : Set X) := by
      have h := (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
      have h2 := h.closure
      rwa [Set.image_univ, (IsDominant.denseRange (f := f)).closure_range] at h2
    exact { isPreirreducible_univ := h.isPreirreducible, toNonempty := ⟨h.nonempty.some⟩ }
  obtain ⟨W, hWne, hW⟩ := exists_isOpenImmersion_of_isBirationalMorphism hf
  haveI := hW
  have hη : genericPoint Y ∈ W :=
    ((genericPoint_spec Y).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  let y : W.toScheme := ⟨genericPoint Y, hη⟩
  have h1 : IsIso ((W.ι ≫ f).stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (W.ι ≫ f) y
  rw [Scheme.Hom.stalkMap_comp] at h1
  have h2' : IsIso (W.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι y
  have h2 : IsIso (f.stalkMap (W.ι y)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (W.ι y)) (W.ι.stalkMap y) h2' h1
  have h3 : IsIso (f.stalkMap (genericPoint Y)) := h2
  have hη' : f (genericPoint Y) = genericPoint X := map_genericPoint_of_isDominant f
  have hbir : IsBirational f := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, ← hη']
      exact Set.bijOn_singleton.mpr rfl
    · obtain rfl : x = genericPoint Y := by
        rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      exact h3
  obtain ⟨V, hV, hiso⟩ := exists_isIso_restrict_of_mem_genericPoints f hbir (genericPoint X)
    (Stacks.Chow.genericPoint_mem_genericPoints X)
  exact ⟨V, by rwa [hη'], hiso⟩

/-- The push-forward of an invertible sheaf along a separated birational morphism of finite
type onto a Noetherian scheme is non-zero. -/
private theorem not_isZero_pushforward {X Y : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    (hf : IsBirationalMorphism f) (F : Y.Modules) [Stacks.Ample.IsInvertibleModule Y F] :
    ¬ Limits.IsZero ((Scheme.Modules.pushforward f).obj F) := by
  obtain ⟨V, hV, hiso⟩ := exists_open_isIso_of_isBirationalMorphism f hf
  obtain ⟨W, -, e, hηW, he⟩ := MMP.Intersection.exists_isTrivializingGenerator F
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  let Z : Y.Opens := f ⁻¹ᵁ V
  haveI : IsOpenImmersion (Z.ι ≫ f) := by
    rw [← morphismRestrict_ι f V]
    infer_instance
  let S : Z.toScheme.Opens := Z.ι ⁻¹ᵁ W
  let V'' : X.Opens := (Z.ι ≫ f) ''ᵁ S
  have hle : f ⁻¹ᵁ V'' ≤ W := by
    intro y hy
    have hy' : f y ∈ ((Z.ι ≫ f) '' (S : Set Z)) := by
      rw [← Scheme.Hom.coe_image]
      exact hy
    obtain ⟨s, hs, hsy⟩ := hy'
    have hsy' : f (Z.ι s) = f y := by
      rw [← Scheme.Hom.comp_apply]
      exact hsy
    have hyZ : y ∈ Z := by
      show f y ∈ V
      rw [← hsy']
      exact s.2
    have hinj := (Z.ι ≫ f).isOpenEmbedding.injective (a₁ := ⟨y, hyZ⟩) (a₂ := s) (by
      rw [Scheme.Hom.comp_apply]
      exact hsy'.symm)
    have hyeq : y = Z.ι s := by rw [← hinj]; rfl
    rw [hyeq]
    exact hs
  have hη : genericPoint Y ∈ f ⁻¹ᵁ V'' := by
    have hZ : genericPoint Y ∈ Z := hV
    have hS : (⟨genericPoint Y, hZ⟩ : Z.toScheme) ∈ (S : Set Z) := hηW
    have hmem : f (genericPoint Y) ∈ ((Z.ι ≫ f) '' (S : Set Z)) := ⟨⟨genericPoint Y, hZ⟩, hS, rfl⟩
    rw [← Scheme.Hom.coe_image] at hmem
    exact hmem
  intro hz
  haveI : Nonempty (f ⁻¹ᵁ V'') := ⟨⟨genericPoint Y, hη⟩⟩
  have hsub := (SheafOfModules.evaluation X.ringCatSheaf (Opposite.op V'')).map_isZero hz
  have hss := ModuleCat.isZero_iff_subsingleton.1 hsub
  let s0 : Γ(F, f ⁻¹ᵁ V'') := F.presheaf.map (homOfLE hle).op e
  have hs0 : s0 = 0 := @Subsingleton.elim _ hss s0 0
  have h1 : (1 : Γ(Y, f ⁻¹ᵁ V'')) = 0 :=
    (he _ hle).1 (show (1 : Γ(Y, f ⁻¹ᵁ V'')) • s0 = (0 : Γ(Y, f ⁻¹ᵁ V'')) • s0 by
      rw [hs0, smul_zero, smul_zero])
  exact one_ne_zero h1

/-- The tensor product of `𝒪_Y`-modules, at the monoidal structure of the Stacks library. -/
private noncomputable abbrev tensorS (Y : Scheme.{u}) (A B : Y.Modules) : Y.Modules :=
  @MonoidalCategoryStruct.tensorObj Y.Modules _
    (@MonoidalCategory.toMonoidalCategoryStruct _ _ (Stacks.SheafInternalHom.schemeMonoidalCategory
        Y)) A B

/-- A non-zero sheaf of modules with generating sections has a generating section whose value at
`⊤` is non-zero. -/
private theorem exists_ne_zero_of_generatingSections {Y : Scheme.{u}}
    {N : SheafOfModules.{u} Y.ringCatSheaf} (σ : N.GeneratingSections) (hN : ¬ Limits.IsZero N) :
    ∃ i, (σ.s i).1 (Opposite.op ⊤) ≠ 0 := by
  by_contra h
  push Not at h
  apply hN
  have hπ : σ.π = 0 := by
    apply N.freeHomEquiv.injective
    funext i
    apply Subtype.ext
    funext X
    have e1 : N.freeHomEquiv σ.π i = σ.s i := by
      change (N.freeHomEquiv (N.freeHomEquiv.symm σ.s)) i = σ.s i
      rw [Equiv.apply_symm_apply]
    rw [e1]
    obtain ⟨U⟩ := X
    have hc := (σ.s i).2 (show Opposite.op (⊤ : Y.Opens) ⟶ Opposite.op U from
      (homOfLE (le_top : U ≤ ⊤)).op)
    have h0 := h i
    rw [← hc, h0]
    have hR : (N.freeHomEquiv (0 : SheafOfModules.free σ.I ⟶ N) i).1 (Opposite.op U) = 0 := by
      show (N.unitHomEquiv (SheafOfModules.ιFree i ≫ 0)).val (Opposite.op U) = 0
      rw [SheafOfModules.unitHomEquiv_apply_coe, Limits.comp_zero]
      have hz : SheafOfModules.Hom.val (0 : SheafOfModules.unit Y.ringCatSheaf ⟶ N) = 0 :=
        (SheafOfModules.forget _).map_zero _ _
      rw [hz]
      have h2 : PresheafOfModules.Hom.app (0 : (SheafOfModules.unit Y.ringCatSheaf).val ⟶ N.val)
          (Opposite.op U) = 0 := (PresheafOfModules.evaluation _ (Opposite.op U)).map_zero _ _
      rw [h2]
      first | rfl | exact LinearMap.zero_apply _ | simp [ModuleCat.hom_zero]
    rw [hR]
    exact (map_zero (ConcreteCategory.hom (N.val.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)))
  exact Limits.IsZero.of_epi_eq_zero σ.π hπ

/-- On a locally Noetherian scheme, a non-zero coherent module acquires a non-zero global
section after a twist by a high power of an ample invertible sheaf. -/
private theorem exists_ne_zero_section_twist {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M] (hM : Stacks.Ample.IsAmple Y M)
    (G : Y.Modules) [SheafOfModules.IsCoherent G] (hG : ¬ Limits.IsZero G) :
    ∃ q : ℕ, ∃ t : Γ(tensorS Y G (Stacks.Ample.tensorPowModule Y M (q : ℤ)), ⊤), t ≠ 0 := by
  obtain ⟨hqc, hft⟩ :=
      Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G
  obtain ⟨n₀, hn₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple M hM G
    hqc hft
  obtain ⟨σ, -⟩ := hn₀ (n₀.toNat : ℤ) (Int.self_le_toNat n₀)
  have hN : ¬ Limits.IsZero (tensorS Y G (Stacks.Ample.tensorPowModule Y M (n₀.toNat : ℤ))) := by
    intro hz
    haveI : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (Y.presheaf) (forget₂ CommRingCat RingCat)
          (Y.ringCatSheaf.2)⟩).flip.obj
        (Stacks.Ample.tensorPowModule Y M (n₀.toNat : ℤ))).IsEquivalence :=
      (Stacks.SheafOfModules.Invertible.isInvertible_iff_tensorRightFunctor_isEquivalence
        Y.presheaf Y.ringCatSheaf.2 _).1 inferInstance
    exact hG (Limits.IsZero.of_full_of_faithful_of_isZero
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (Y.presheaf) (forget₂ CommRingCat RingCat)
          (Y.ringCatSheaf.2)⟩).flip.obj (Stacks.Ample.tensorPowModule Y M (n₀.toNat : ℤ))) G
      (hz.of_iso (Stacks.SheafOfModules.tensorObjIso Y.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) G
        (Stacks.Ample.tensorPowModule Y M (n₀.toNat : ℤ))).symm))
  obtain ⟨i, hi⟩ := exists_ne_zero_of_generatingSections σ hN
  exact ⟨n₀.toNat, (σ.s i).1 (Opposite.op ⊤), hi⟩

/-- A Cartier divisor `L` on `Y` is linearly equivalent over `X` to an effective divisor
`E = div φ + L + N`, with `N` Cartier and `𝒪_Y(N)` the pull-back of an invertible
`𝒪_X`-module. -/
private theorem exists_effective_of_isCartier
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsGrothendieckProjective sX)
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {g : Y ⟶ X} (hY : IsNormalVariety k (g ≫ sX)) (hg : IsGrothendieckProjective g)
    (hgb : IsBirationalMorphism g) (L : Divisor Y) (hL : L.IsCartier) :
    ∃ (E N : Divisor Y) (φ : (RationalFunctions Y)ˣ), 0 ≤ E ∧ N.IsCartier ∧
      (∃ 𝒩 : X.Modules, Stacks.Ample.IsInvertibleModule X 𝒩 ∧
        Nonempty (N.divisorialSheaf ≅ (Scheme.Modules.pullback g).obj 𝒩)) ∧
      E = principalDivisor φ + (L + N) := by
  classical
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsProper g := hg.isProper
  haveI : LocallyOfFiniteType g := hg.locallyOfFiniteType
  haveI : LocallyOfFiniteType sX := hX.locallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : QuasiCompact sX := hX.quasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hXm : IsProjectiveMorphism sX := (isProjective_iff_isProjectiveMorphism_of_isAffine sX).1 hX
  obtain ⟨-, M, hMinv, hMamp⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective sX hXm.isHQuasiProjective
  have hM : Stacks.Ample.IsAmple X M :=
    Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sX M hMamp
  haveI := hMinv
  haveI hFinv := hL.isInvertibleModule_divisorialSheaf
  set F0 := L.divisorialSheaf with hF0
  haveI : SheafOfModules.IsCoherent F0 :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Y F0
  haveI : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward g).obj F0) :=
    ProperCoherenceWitness.isCoherent_pushforward g F0
  have hG := not_isZero_pushforward g hgb F0
  obtain ⟨q, t, ht⟩ := exists_ne_zero_section_twist M hM _ hG
  haveI hMq : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X M (q : ℤ)) :=
    inferInstance
  have hproj : ∃ t' : Γ(MonoidalCategory.tensorObj F0 ((Scheme.Modules.pullback g).obj
      (Stacks.Ample.tensorPowModule X M (q : ℤ))), ⊤), t' ≠ 0 := by
    let e0 := Stacks.SheafOfModules.tensorObjIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)
      ((Scheme.Modules.pushforward g).obj F0) (Stacks.Ample.tensorPowModule X M (q : ℤ))
    haveI : Stacks.SheafOfModules.IsInvertible X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)
        (Stacks.Ample.tensorPowModule X M (q : ℤ)) := inferInstance
    let pf := @Stacks.ProjectionFormula.projectionFormulaIso Y.toRingedSpace X.toRingedSpace
      g.toLRSHom.toShHom F0 (Stacks.Ample.tensorPowModule X M (q : ℤ)) this
    let E := e0 ≪≫ pf
    have hbij := ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).mapIso E).hom)
    exact ⟨(SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).map E.hom t,
      fun h => ht (hbij.1 (h.trans (map_zero _).symm))⟩
  obtain ⟨t', ht'⟩ := hproj
  haveI hQinv : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback g).obj
      (Stacks.Ample.tensorPowModule X M (q : ℤ))) := MMP.Mori.isInvertible_pullback_obj g _
  obtain ⟨N, hNc, ⟨eN⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso
    ((Scheme.Modules.pullback g).obj (Stacks.Ample.tensorPowModule X M (q : ℤ)))
  have eLN : MonoidalCategory.tensorObj F0 ((Scheme.Modules.pullback g).obj
      (Stacks.Ample.tensorPowModule X M (q : ℤ))) ≅ (L + N).divisorialSheaf :=
    (Iso.refl _ : MonoidalCategory.tensorObj F0 ((Scheme.Modules.pullback g).obj
      (Stacks.Ample.tensorPowModule X M (q : ℤ))) ≅ Stacks.RelativeVeryAmple.tensorModules Y F0
        ((Scheme.Modules.pullback g).obj (Stacks.Ample.tensorPowModule X M (q : ℤ)))) ≪≫
      (Stacks.RelativeVeryAmple.tensorModulesMapIso Y (Iso.refl F0) eN.symm) ≪≫
      (hL.divisorialSheafTensorIso hNc)
  have hnz : ∃ σ : (L + N).divisorialSubmodule ⊤, σ ≠ 0 := by
    have hbij := ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).mapIso eLN).hom)
    exact ⟨(SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).map eLN.hom t',
      fun h => ht' (hbij.1 (h.trans (map_zero _).symm))⟩
  obtain ⟨σ, hσ⟩ := hnz
  exact ⟨(L + N).zeroDivisor σ hσ, N, (Divisor.isUnit_sectionToRationalFunctions hσ).unit,
    Divisor.zeroDivisor_nonneg _ σ hσ, hNc,
    ⟨Stacks.Ample.tensorPowModule X M (q : ℤ), hMq, ⟨eN⟩⟩, Divisor.zeroDivisor_eq _ σ hσ⟩

/-- **Every `ℝ`-Cartier divisor is effective over a projective birational base.** Let
`g : Y ⟶ X` be a projective birational morphism, with `X` projective over a field `k` and `Y` a
normal variety over `k`, and let `D` be an `ℝ`-Cartier divisor on `Y`. Then there is an
`ℝ`-divisor `D' ≥ 0` with `D ∼_{ℝ,X} D'`. -/
@[mmp "lem_bqp_effective_over_birational"]
public theorem exists_nonneg_rLinearlyEquivalentOver_of_isBirationalMorphism
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsGrothendieckProjective sX)
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {g : Y ⟶ X} (hY : IsNormalVariety k (g ≫ sX)) (hg : IsGrothendieckProjective g)
    (hgb : IsBirationalMorphism g) {D : RDivisor Y} (hD : IsCartierCombination D) :
    ∃ D' : RDivisor Y, 0 ≤ D' ∧ RLinearlyEquivalentOver g D D' := by
  classical
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  let L' : Fin m → Divisor Y := fun j => if 0 ≤ r j then L j else -L j
  let r' : Fin m → ℝ := fun j => |r j|
  have hL' : ∀ j, (L' j).IsCartier := fun j => by
    by_cases h : 0 ≤ r j
    · simpa only [L', if_pos h] using hL j
    · simpa only [L', if_neg h] using (hL j).neg
  have hD' : D = ∑ j, r' j • Divisor.toRDivisor (L' j) := by
    rw [hDeq]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ r j
    · simp only [L', r', if_pos h, abs_of_nonneg h, toRDivisor_eq_mapCoeffs']
    · simp only [L', r', if_neg h, abs_of_neg (not_le.1 h), map_neg, neg_smul, smul_neg,
        neg_neg, toRDivisor_eq_mapCoeffs']
  choose E N φ hE hN hNsheaf hEeq using fun j =>
    exists_effective_of_isCartier hX hY hg hgb (L' j) (hL' j)
  refine ⟨∑ j, r' j • Divisor.toRDivisor (E j), ?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => smul_nonneg (abs_nonneg _) ?_
    intro P
    have : (0 : ℤ) ≤ E j P := hE j P
    have h2 : (0 : ℝ) ≤ ((E j P : ℤ) : ℝ) := Int.cast_nonneg this
    exact h2
  · refine ⟨m, m, fun j => -r' j, φ, fun j => -r' j, N, fun j => ⟨hN j, hNsheaf j⟩, ?_⟩
    rw [hD', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, hEeq j, map_add, map_add]
    have h : Divisor.toRDivisor (L' j) - (Divisor.toRDivisor (principalDivisor (φ j)) +
        (Divisor.toRDivisor (L' j) + Divisor.toRDivisor (N j))) =
        -Divisor.toRDivisor (principalDivisor (φ j)) + -Divisor.toRDivisor (N j) := by abel
    simp only [h, smul_add, smul_neg, neg_smul]

end MMP.Mori.RDivisor
