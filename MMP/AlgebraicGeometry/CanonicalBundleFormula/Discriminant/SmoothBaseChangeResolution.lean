module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.GenericLocusResolution
public import MMP.AlgebraicGeometry.Divisor.Canonical.SmoothBaseChange
public import MMP.AlgebraicGeometry.Morphisms.Smooth.NormalOfSmooth
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.FixedPartResolutionAux
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
import all MMP.AlgebraicGeometry.MMP.Flip.FlipPreservesCanonical
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimension
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationVariety

/-!
# Smooth base change of a resolution over the generic locus

Let `f : X ⟶ Y` be a dominant morphism of integral schemes over a field `k` of characteristic
zero, `μ : X̃ ⟶ X` a birational morphism from a smooth variety such that `p = μ ≫ f` is a
contraction, and `T° ⊆ Y_sm` an open subset over which `p` is smooth. Let `α : Y' ⟶ Y` be a
proper, dominant, generically finite morphism of `k`-varieties from a normal variety, and
`U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open subset. Put `W'' = X̃ ×_Y U'`, with projections
`pr : W'' ⟶ X̃` and `g'' : W'' ⟶ U'`. Then:

* `W''` is a smooth variety, and `pr` and `g''` are dominant;
* `g''` is smooth, proper and surjective;
* `a ⊗ c ↦ (μ ∘ pr)^* a · g''^* c` is a ring isomorphism `k(X) ⊗_{k(Y)} k(Y') ≃ k(W'')`;
* for a non-zero rational `n`-form `Ω` on `X` (`n = dim X`), every `ℝ`-divisor `B̃` on `X̃`
  and every non-zero rational top form `ω` on `Y`, the divisor
  `R' = div_{U'}(α^*ω) - α^* div_Y(ω)|_{U'}` is effective, and with
  `K_{X̃} = div(μ^*Ω)` and `K_{W''} = div(pr^* μ^*Ω)`,
  `pr^*(K_{X̃} + B̃) = K_{W''} + pr^*B̃ - g''^*R'`; that is,
  `B'' = pr^*(K_{X̃} + B̃) - K_{W''}` equals `pr^*B̃ - g''^*R'`.

The divisor identity is the smooth canonical base change formula
(`Mori.divisorOfForm_pullbackRationalPluriForms_pullbackFst`) for `p⁻¹(T°) ⟶ T°` and `U' ⟶ T°`; the
integrality of `W''` and its function field come from the geometric integrality of the generic
fibre of the contraction `p`, and `R' ≥ 0` because `T°` and `U'` are smooth, so that `α^*` of a
local generator of the canonical sheaf of `T°` is a regular top form on `U'`.

## Main results

* `Flips.IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback`: `W''` is a smooth
  variety, `g''` is smooth, proper and surjective, `k(X) ⊗_{k(Y)} k(Y') ≃ k(W'')`, and
  `pr^*(K_{X̃} + B̃) = K_{W''} + pr^*B̃ - g''^*R'` with `R' ≥ 0`.

## Implementation notes

* `W''` is `pullback (μ ≫ f) (U'.ι ≫ α)`, with `pr = pullback.fst` and `g'' = pullback.snd`, and
  `k`-structure `pr ≫ μ ≫ s_X`. The instances on `W''` needed to speak of its divisors and
  function field (integrality, local Noetherianity, normality, quasi-compactness) and the
  dominance of `pr` and `g''`, needed for pull-backs of forms and rational functions, are part of
  the conclusion.
* The data `(μ, T°)` are required to have only the properties used: `μ` birational, `X̃` smooth,
  `p` a contraction, smooth over `T°`, and `T° ⊆ Y_sm`; these are among the properties of
  `Flips.IsKltTrivialFibration.exists_resolution_relativeSNC`. The klt-trivial structure of `f`
  plays no role, and the boundary `B̃` is an arbitrary `ℝ`-divisor on `X̃`.
* `α^* div_Y(ω)|_{U'}` is the pull-back of the Weil divisor `div_Y(ω)` along `U' ⟶ Y`
  (`Mori.Divisor.IsPullback`); it is determined since `div_Y(ω)` is Cartier on the smooth
  `T° ⊇ α(U')`. The conclusion gives `R'` through `α^* div_Y(ω)|_{U'} = div_{U'}(α^*ω) - R'`.
* The pull-backs to `W''` of `ℝ`-divisors are `ℝ`-Cartier pull-backs (`Flips.IsRCartierPullback`),
  and `B''` is `pr^*B̃ - g''^*R'`, characterised by `K_{W''} + B'' = pr^*(K_{X̃} + B̃)`.
* Generic finiteness of `α` is the finiteness of `k(Y')` over `k(Y)`. The quasi-compactness of
  `U'`, automatic for an open subset of a variety, is an instance argument. [Ambro2004] works over
  `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace MMP.Flips

open MMP.Mori

/-! ### Geometry of the base change over the open `T` -/

/-- The base change of `p ∣_ T` along `β' : U ⟶ T` is the base change of `p` along `β' ≫ T.ι`. -/
private theorem squareA {X Y U : Scheme.{u}} (p : X ⟶ Y) (T : Y.Opens) (β' : U ⟶ T.toScheme) :
    IsPullback (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) (pullback.snd (p ∣_ T) β') p
      (β' ≫ T.ι) :=
  (IsPullback.of_hasPullback (p ∣_ T) β').paste_horiz (isPullback_morphismRestrict p T).flip

private theorem snd_eq {X Y U : Scheme.{u}} (p : X ⟶ Y) (T : Y.Opens) (β' : U ⟶ T.toScheme) :
    pullback.snd p (β' ≫ T.ι) =
      inv (squareA p T β').isoPullback.hom ≫ pullback.snd (p ∣_ T) β' := by
  rw [IsIso.eq_inv_comp, (squareA p T β').isoPullback_hom_snd]

private theorem snd_props {X Y U : Scheme.{u}} (p : X ⟶ Y) (T : Y.Opens) (β' : U ⟶ T.toScheme)
    [Smooth (p ∣_ T)] [IsProper (p ∣_ T)] [Surjective (p ∣_ T)] :
    Smooth (pullback.snd p (β' ≫ T.ι)) ∧ IsProper (pullback.snd p (β' ≫ T.ι)) ∧
      Surjective (pullback.snd p (β' ≫ T.ι)) := by
  rw [snd_eq]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- If a base change `p ×_Y U → U` is flat and the fibre over the generic point of the integral
`U` is irreducible, then `p ×_Y U` is irreducible. -/
private theorem irreducibleSpace_pullback_of_flat {X Y U : Scheme.{u}} (p : X ⟶ Y) (β : U ⟶ Y)
    [IsIntegral U] [Flat (pullback.snd p β)]
    [IrreducibleSpace (pullback p (U.fromSpecResidueField (genericPoint U) ≫ β) : Scheme.{u})] :
    IrreducibleSpace (pullback p β : Scheme.{u}) := by
  set η := genericPoint U with hη
  let m := pullback.map p (U.fromSpecResidueField η ≫ β) p β (𝟙 X) (U.fromSpecResidueField η)
    (𝟙 Y) (by simp) (by simp)
  have hr : Set.range m = pullback.snd p β ⁻¹' {η} := by
    rw [Scheme.Pullback.range_map]
    simp [Scheme.range_fromSpecResidueField]
  have hF : IsIrreducible (Set.range m) := by
    have := (IrreducibleSpace.isIrreducible_univ (pullback p (U.fromSpecResidueField η ≫ β) :
      Scheme.{u})).image m m.continuous.continuousOn
    rwa [Set.image_univ] at this
  have hcl : closure (Set.range m) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨w', hw', hw'η⟩ := Flat.generalizingMap (pullback.snd p β)
      (show η ⤳ pullback.snd p β w from _root_.genericPoint_specializes _)
    refine closure_mono (Set.singleton_subset_iff.2 (show w' ∈ Set.range m from ?_))
      (specializes_iff_mem_closure.1 hw')
    rw [hr]; exact hw'η
  have hirr : IsIrreducible (Set.univ : Set (pullback p β : Scheme.{u})) := hcl ▸ hF.closure
  exact (irreducibleSpace_def _).mpr hirr

/-- A morphism that is smooth at every point over an open `T` restricts to a smooth morphism over
`T`. -/
private theorem smooth_morphismRestrict {X Y : Scheme.{u}} (p : X ⟶ Y)
    [LocallyOfFinitePresentation p] (T : Y.Opens)
    (h : ∀ x : X, p x ∈ T → x ∈ Scheme.Hom.smoothLocus p) : Smooth (p ∣_ T) := by
  have h1 : Smooth ((p ⁻¹ᵁ T).ι ≫ p) := by
    have : LocallyOfFinitePresentation ((p ⁻¹ᵁ T).ι ≫ p) := inferInstance
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      eq_top_iff]
    rintro ⟨x, hx⟩ -
    exact h x hx
  rw [← morphismRestrict_ι] at h1
  have hP : IsPullback (𝟙 (p ⁻¹ᵁ T : Scheme.{u})) (p ∣_ T) ((p ∣_ T) ≫ T.ι) T.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hP h1

/-- The generic fibre of a base change `p ×_Y U` is integral if the generic fibre of `p` is
geometrically integral. -/
private theorem isIntegral_pullback_generic {X Y U : Scheme.{u}} [IsIntegral Y] [IsIntegral U]
    (p : X ⟶ Y) (hG : GeometricallyIntegral (p.fiberToSpecResidueField (genericPoint Y)))
    (β : U ⟶ Y) [IsDominant β] :
    IsIntegral (pullback p (U.fromSpecResidueField (genericPoint U) ≫ β) : Scheme.{u}) := by
  obtain ⟨ρ, hρ⟩ := IsContraction.exists_factor_residueField
    (K := U.residueField (genericPoint U)) (U.fromSpecResidueField (genericPoint U) ≫ β)
    (genericPoint Y) (by
      have h1 : ∀ q, U.fromSpecResidueField (genericPoint U) q = genericPoint U := fun q => by
        have := Set.mem_range_self (f := U.fromSpecResidueField (genericPoint U)) q
        rwa [Scheme.range_fromSpecResidueField] at this
      exact (congrArg β (h1 _)).trans (apply_genericPoint_eq_genericPoint β))
  rw [hρ]
  exact IsContraction.isIntegral_pullback_of_geometricallyIntegral p _ hG ρ

/-- The base change `p ×_Y U` of a map smooth over `T` along `U ⟶ T ⊆ Y` is a normal integral
scheme when the generic fibre of `p` is geometrically integral and `U` is normal and integral. -/
private theorem isNormal_isIntegral_pullback {X Y U : Scheme.{u}} [IsIntegral Y] [IsIntegral U]
    [IsNormal U] (p : X ⟶ Y) (hG : GeometricallyIntegral (p.fiberToSpecResidueField (genericPoint Y)))
    (T : Y.Opens) (β' : U ⟶ T.toScheme) [IsDominant (β' ≫ T.ι)] [Smooth (p ∣_ T)]
    [IsProper (p ∣_ T)] [Surjective (p ∣_ T)] :
    IsNormal (pullback p (β' ≫ T.ι) : Scheme.{u}) ∧
      IsIntegral (pullback p (β' ≫ T.ι) : Scheme.{u}) := by
  obtain ⟨hs, -, -⟩ := snd_props p T β'
  haveI := hs
  haveI hN : IsNormal (pullback p (β' ≫ T.ι) : Scheme.{u}) :=
    IsNormal.of_smooth (pullback.snd p (β' ≫ T.ι))
  haveI : IsIntegral (pullback p (U.fromSpecResidueField (genericPoint U) ≫ (β' ≫ T.ι)) :
      Scheme.{u}) := isIntegral_pullback_generic p hG (β' ≫ T.ι)
  haveI := irreducibleSpace_pullback_of_flat p (β' ≫ T.ι)
  exact ⟨hN, isIntegral_of_irreducibleSpace_of_isReduced _⟩

section Geometry

variable {k : Type u} [Field k] [CharZero k] {X' Y U : Scheme.{u}}
  {sX' : X' ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {p : X' ⟶ Y}

private theorem locallyOfFinitePresentation_of_isContraction [IsLocallyNoetherian Y]
    (hp : IsContraction k sY sX' p) : LocallyOfFinitePresentation p := by
  haveI := hp.isVariety_source.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType p := by
    have h := hp.comp_eq
    haveI : LocallyOfFiniteType (p ≫ sY) := by rw [h]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := p) (g := sY) inferInstance
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

private theorem surjective_of_isContraction [IsIntegral X'] [IsIntegral Y]
    (hp : IsContraction k sY sX' p) [IsDominant p] : Surjective p := by
  haveI := hp.isProper
  exact Surjective.of_universallyClosed_of_isDominant p

/-- The restriction of a contraction over an open over which it is smooth is smooth, proper and
surjective. -/
private theorem restrict_props [IsIntegral X'] [IsIntegral Y] [IsLocallyNoetherian Y]
    (hp : IsContraction k sY sX' p) [IsDominant p] (T : Y.Opens)
    (hpT : ∀ x : X', p x ∈ T → x ∈ Mori.smoothLocus p) :
    Smooth (p ∣_ T) ∧ IsProper (p ∣_ T) ∧ Surjective (p ∣_ T) := by
  haveI := locallyOfFinitePresentation_of_isContraction hp
  haveI := hp.isProper
  haveI := surjective_of_isContraction hp
  refine ⟨smooth_morphismRestrict p T fun x hx => ?_, inferInstance, inferInstance⟩
  rw [← smoothLocus_eq_smoothLocus]
  exact hpT x hx

/-- The base change `W = X' ×_Y U` of a contraction smooth over `T` along `U ⟶ T ⊆ Y`, with `U`
normal and integral: `W ⟶ U` is smooth, proper, surjective and `W` is a normal integral scheme. -/
private theorem snd_props_of_isContraction [IsIntegral X'] [IsNormal X'] [IsIntegral Y]
    [IsLocallyNoetherian Y] (hp : IsContraction k sY sX' p) [IsDominant p] (T : Y.Opens)
    (hpT : ∀ x : X', p x ∈ T → x ∈ Mori.smoothLocus p) [IsIntegral U] [IsNormal U]
    (β' : U ⟶ T.toScheme) [IsDominant (β' ≫ T.ι)] :
    Smooth (pullback.snd p (β' ≫ T.ι)) ∧ IsProper (pullback.snd p (β' ≫ T.ι)) ∧
      Surjective (pullback.snd p (β' ≫ T.ι)) ∧
      IsNormal (pullback p (β' ≫ T.ι) : Scheme.{u}) ∧
      IsIntegral (pullback p (β' ≫ T.ι) : Scheme.{u}) := by
  obtain ⟨h1, h2, h3⟩ := restrict_props hp T hpT
  haveI := h1; haveI := h2; haveI := h3
  obtain ⟨hs, hpr, hsu⟩ := snd_props p T β'
  obtain ⟨hN, hI⟩ := isNormal_isIntegral_pullback p
    (IsContraction.geometricallyIntegral_fiberToSpecResidueField_genericPoint hp) T β'
  exact ⟨hs, hpr, hsu, hN, hI⟩

/-- The structure morphism of `W = X' ×_Y U` over `k` factors through `W ⟶ U`. -/
private theorem fst_comp_eq [IsIntegral X'] (hp : IsContraction k sY sX' p) {β : U ⟶ Y}
    (hβ : β ≫ sY = sU) :
    pullback.fst p β ≫ sX' = pullback.snd p β ≫ sU := by
  rw [← hβ, ← hp.comp_eq, ← Category.assoc, pullback.condition, Category.assoc]

/-- The variety structure and smoothness of `W = X' ×_Y U` over `k`. -/
private theorem structure_props [IsIntegral X'] [IsNormal X'] [IsIntegral Y]
    [IsLocallyNoetherian Y] (hp : IsContraction k sY sX' p) [IsDominant p] (T : Y.Opens)
    (hpT : ∀ x : X', p x ∈ T → x ∈ Mori.smoothLocus p) [IsIntegral U] [IsNormal U]
    (hU : Mori.IsVariety k sU) (hsU : IsSmoothScheme sU)
    (β' : U ⟶ T.toScheme) [IsDominant (β' ≫ T.ι)] (hβ : β' ≫ T.ι ≫ sY = sU) :
    Mori.IsVariety k (pullback.fst p (β' ≫ T.ι) ≫ sX') ∧
      IsSmoothScheme (pullback.fst p (β' ≫ T.ι) ≫ sX') ∧
      IsLocallyNoetherian (pullback p (β' ≫ T.ι) : Scheme.{u}) ∧
      CompactSpace (pullback p (β' ≫ T.ι) : Scheme.{u}) := by
  obtain ⟨hsm, hpr, hsu, hN, hI⟩ := snd_props_of_isContraction hp T hpT β'
  have hβ' : (β' ≫ T.ι) ≫ sY = sU := by rwa [Category.assoc]
  rw [fst_comp_eq hp hβ']
  haveI := hsm; haveI := hpr; haveI := hI
  have hUv := (Mori.isVariety_iff k sU).mp hU
  haveI := hUv.2.1; haveI := hUv.2.2.1; haveI := hUv.2.2.2
  haveI : LocallyOfFinitePresentation sU := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    inferInstance
  have hv : Mori.IsVariety k (pullback.snd p (β' ≫ T.ι) ≫ sU) :=
    (Mori.isVariety_iff k _).mpr ⟨hI, inferInstance, inferInstance, inferInstance⟩
  haveI := hv.toLocallyOfFiniteType
  refine ⟨hv, ?_, LocallyOfFiniteType.isLocallyNoetherian
    (pullback.snd p (β' ≫ T.ι) ≫ sU), ?_⟩
  · rw [isSmoothScheme_iff]
    haveI : Smooth sU := (isSmoothScheme_iff sU).mp hsU
    infer_instance
  · exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (β' ≫ T.ι) ≫ sU)

/-- The projections of `W = X' ×_Y U` are dominant. -/
private theorem dominant_props [IsIntegral X'] [IsNormal X'] [IsIntegral Y]
    [IsLocallyNoetherian Y] (hp : IsContraction k sY sX' p) [IsDominant p] (T : Y.Opens)
    (hpT : ∀ x : X', p x ∈ T → x ∈ Mori.smoothLocus p) [IsIntegral U] [IsNormal U]
    (β' : U ⟶ T.toScheme) [IsDominant (β' ≫ T.ι)] :
    IsDominant (pullback.fst p (β' ≫ T.ι)) ∧ IsDominant (pullback.snd p (β' ≫ T.ι)) := by
  obtain ⟨hsm, hpr, hsu, hN, hI⟩ := snd_props_of_isContraction hp T hpT β'
  refine ⟨?_, inferInstance⟩
  obtain ⟨h1, h2, h3⟩ := restrict_props hp T hpT
  haveI := h1
  haveI : IsDominant β' := IsDominant.of_comp_of_isOpenImmersion β' T.ι
  haveI : UniversallyOpen (p ∣_ T) := UniversallyOpen.of_flat _
  haveI := isDominant_pullbackFst_of_isOpenMap (p ∣_ T) β' (Scheme.Hom.isOpenMap _)
  haveI := surjective_of_isContraction hp
  haveI : Nonempty (p ⁻¹ᵁ T) := by
    obtain ⟨u⟩ : Nonempty U := inferInstance
    obtain ⟨x, hx⟩ := (inferInstance : Surjective p).surj (T.ι (β' u))
    exact ⟨⟨x, by show p x ∈ T; rw [hx]; exact (β' u).2⟩⟩
  haveI : IsDominant (p ⁻¹ᵁ T).ι :=
    Opens.isDominant_ι ((p ⁻¹ᵁ T).isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  have : pullback.fst p (β' ≫ T.ι) =
      inv (squareA p T β').isoPullback.hom ≫ (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) := by
    rw [IsIso.eq_inv_comp, (squareA p T β').isoPullback_hom_fst]
  rw [this]
  infer_instance

/-- An open subscheme contained in the smooth locus of a variety is a smooth scheme over `k`. -/
private theorem isSmoothScheme_of_le_smoothLocus {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}
    [LocallyOfFiniteType s] [IsLocallyNoetherian Z] (V : Z.Opens)
    (h : V ≤ Mori.smoothLocus s) : IsSmoothScheme (V.ι ≫ s) := by
  haveI : LocallyOfFinitePresentation s :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [isSmoothScheme_iff, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
  rintro x -
  have := h x.2
  rwa [smoothLocus_eq_smoothLocus] at this

end Geometry

/-! ### Effectivity of the ramification divisor -/

section Ramification

open MMP.Threefold.Resolution

variable {k : Type u} [Field k] [CharZero k] {T U : Scheme.{u}} {sT : T ⟶ Spec (.of k)}

/-- A top form generating the stalk at `β'(η_E)` has non-zero image in `Ω^l_{𝒪_{U,E}/k}`, for a
dominant morphism `β'` of varieties of the same dimension, in characteristic zero. -/
private theorem topFormsMap_stalk_localRing_ne_zero' (β' : U ⟶ T)
    [IsIntegral T] [LocallyOfFiniteType sT] [IsIntegral U] [IsLocallyNoetherian U]
    [LocallyOfFiniteType (β' ≫ sT)] [IsDominant β'] {l : ℕ}
    (hT : topologicalKrullDim T = l) (hU : topologicalKrullDim U = l)
    (E : MMP.Mori.PrimeDivisor U)
    {σA : letI := stalkAlgebra sT (β' E.genericPoint)
      ⋀[T.presheaf.stalk (β' E.genericPoint)]^l Ω[T.presheaf.stalk (β' E.genericPoint)⁄k]}
    (h0A : letI := stalkAlgebra sT (β' E.genericPoint)
      letI := functionFieldAlgebra sT
      haveI := isScalarTower_stalk_functionField sT (β' E.genericPoint)
      topFormsMap k (T.presheaf.stalk (β' E.genericPoint)) T.functionField l σA ≠ 0) :
    letI := stalkAlgebra sT (β' E.genericPoint)
    letI := stalkAlgebra (β' ≫ sT) E.genericPoint
    letI := (β'.stalkMap E.genericPoint).hom.toAlgebra
    haveI := isScalarTower_stalkMap sT β' E.genericPoint
    topFormsMap k (T.presheaf.stalk (β' E.genericPoint)) E.localRing l σA ≠ 0 := by
  let := stalkAlgebra sT (β' E.genericPoint)
  let := functionFieldAlgebra sT
  have := isScalarTower_stalk_functionField sT (β' E.genericPoint)
  let := stalkAlgebra (β' ≫ sT) E.genericPoint
  let := functionFieldAlgebra (β' ≫ sT)
  have := isScalarTower_stalk_functionField (β' ≫ sT) E.genericPoint
  let := functionFieldMapAlgebra β'
  have := isScalarTower_functionFieldMap sT β'
  let := (β'.stalkMap E.genericPoint).hom.toAlgebra
  have := isScalarTower_stalkMap sT β' E.genericPoint
  let : Algebra (T.presheaf.stalk (β' E.genericPoint)) U.functionField :=
    ((algebraMap T.functionField U.functionField).comp
      (algebraMap (T.presheaf.stalk (β' E.genericPoint)) T.functionField)).toAlgebra
  have : IsScalarTower (T.presheaf.stalk (β' E.genericPoint)) T.functionField U.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (T.presheaf.stalk (β' E.genericPoint)) E.localRing U.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      MMP.Mori.functionFieldMap_algebraMap_stalk β' E.genericPoint a
  have : IsScalarTower k (T.presheaf.stalk (β' E.genericPoint)) U.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k T.functionField U.functionField,
        IsScalarTower.algebraMap_apply k (T.presheaf.stalk (β' E.genericPoint)) T.functionField]
      rfl
  intro h0
  have e1 := MMP.Threefold.Mori.Helpers.topFormsMap_comp (k := k) (A := T.presheaf.stalk
    (β' E.genericPoint)) (B := E.localRing) (C := U.functionField) (d := l) σA
  have e2 := MMP.Threefold.Mori.Helpers.topFormsMap_comp (k := k) (A := T.presheaf.stalk
    (β' E.genericPoint)) (B := T.functionField) (C := U.functionField) (d := l) σA
  rw [h0, map_zero, ← e2] at e1
  obtain ⟨ω₀, hω₀⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq (sX := sT) (f := β') hT hU
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (hω₀.1 ▸ Submodule.mem_top : topFormsMap k (T.presheaf.stalk (β' E.genericPoint))
      T.functionField l σA ∈ _)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact h0A ht.symm
  rw [← ht, map_smul, ← algebraMap_smul U.functionField t] at e1
  exact smul_ne_zero ((map_ne_zero _).mpr ht0) hω₀.2.2 e1.symm

/-- `0 ≤ div(β'^*ω) - β'^* div(ω)` for a dominant morphism of smooth varieties of the same
dimension. -/
private theorem effective_ramification (β' : U ⟶ T)
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    (hsT : IsSmoothScheme sT)
    [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U] [CompactSpace U]
    [LocallyOfFiniteType (β' ≫ sT)] (hsU : IsSmoothScheme (β' ≫ sT)) [IsDominant β']
    {l : ℕ} (hT : topologicalKrullDim T = l) (hU : topologicalKrullDim U = l)
    (ω : RationalPluriForms sT l 1) (hω : ω ≠ 0)
    (hω' : pullbackRationalPluriForms sT β' ω ≠ 0)
    (D' : Divisor U)
    (hB : ∀ Z : irreducibleComponents U, β' (componentGenericPoint U Z) ∉ (divisorOfForm ω).supp)
    (hD' : (divisorOfForm ω).IsPullback β' hB D') :
    0 ≤ divisorOfForm (pullbackRationalPluriForms sT β' ω) - D' := by
  intro E
  haveI : Smooth sT := smooth_of_isSmoothScheme hsT
  haveI : Smooth (β' ≫ sT) := smooth_of_isSmoothScheme hsU
  have hc : (divisorOfForm ω).IsCartier := isCartier_of_isSmoothScheme hsT _
  obtain ⟨V, hxV, φ, hφ⟩ := hc (β' E.genericPoint)
  set Z0 := MMP.Mori.pointComponent (β' E.genericPoint) with hZ0
  have hcoef := MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hD' hφ E hxV Z0
  set g := MMP.Threefold.Mori.Helpers.evalFF Z0 (φ : MMP.Mori.RationalFunctions T) with hgdef
  have hg : g ≠ 0 := (φ.isUnit.map _).ne_zero
  set x := β' E.genericPoint with hx
  letI := stalkAlgebra sT x
  letI := functionFieldAlgebra sT
  haveI := isScalarTower_stalk_functionField sT x
  obtain ⟨σA, hσA, h0A⟩ := exists_topForms_generator_stalk sT hT x
  set c := formCoeff (k := k) (K := T.functionField) (m := 1) (T.presheaf.stalk x) hσA h0A ω
    with hcdef
  have hc0 : c ≠ 0 := fun h => hω ((formCoeff_eq_zero_iff (K := T.functionField) (m := 1) hσA h0A
    ω).mp h)
  have hΓ : ∀ Γ : MMP.Mori.PrimeDivisor T, x ∈ Γ.support →
      T.ord c Γ.genericPoint = T.ord g Γ.genericPoint := by
    intro Γ hΓ
    rw [← ordForm_eq_ord_formCoeff sT x Γ hΓ hσA h0A ω]
    have := hφ Γ ⟨x, hΓ, hxV⟩
    rw [coeff_divisorOfForm] at this
    rw [this, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
    have : Γ.component = Z0 :=
      Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
    rw [this]
  have hsum := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := β') E (p := Fin 2)
    ![c, g] (by intro j; fin_cases j <;> simp [hc0, hg]) ![1, -1] (by
      intro Γ hΓ'
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hΓ Γ hΓ']
      ring)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_one, mul_one, mul_neg, Int.cast_neg] at hsum
  have hcg : U.ord (functionFieldMap β' c) E.genericPoint =
      U.ord (functionFieldMap β' g) E.genericPoint := by
    have : (U.ord (functionFieldMap β' c) E.genericPoint : ℝ) =
        U.ord (functionFieldMap β' g) E.genericPoint := by linarith
    exact_mod_cast this
  letI := stalkAlgebra (β' ≫ sT) E.genericPoint
  letI := functionFieldAlgebra (β' ≫ sT)
  haveI := isScalarTower_stalk_functionField (β' ≫ sT) E.genericPoint
  obtain ⟨σB, hσB, h0B⟩ := E.exists_topForms_generator (sX := β' ≫ sT)
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq hU)
  letI := (β'.stalkMap E.genericPoint).hom.toAlgebra
  haveI := isScalarTower_stalkMap sT β' E.genericPoint
  obtain ⟨h, hrel⟩ : ∃ h : E.localRing, topFormsMap k (T.presheaf.stalk x) E.localRing l σA =
      h • σB := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hσB ▸ Submodule.mem_top :
      topFormsMap k (T.presheaf.stalk x) E.localRing l σA ∈ _)
    exact ⟨t, ht.symm⟩
  have hne := topFormsMap_stalk_localRing_ne_zero' (sT := sT) β' hT hU E h0A
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hrel
    exact hne hrel
  have hh : algebraMap E.localRing U.functionField h ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hh0)
  have hord := ordForm_pullbackRationalPluriForms_eq sT β' E hσA h0A hσB h0B h hrel hh hω
  have hnn : 0 ≤ U.ord (algebraMap E.localRing U.functionField h) E.genericPoint :=
    Helpers_lem_iit_fixed_part_resolution.ord_algebraMap_stalk_nonneg E
      (y := E.genericPoint) (by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl) h
  change (0 : ℤ) ≤ (divisorOfForm (pullbackRationalPluriForms sT β' ω)).coeff E - D'.coeff E
  rw [coeff_divisorOfForm, hcoef, ← hcg]
  change 0 ≤ E.ordForm (pullbackRationalPluriForms sT β' ω) - _
  rw [hord, ← hcdef]
  simpa using hnn

end Ramification

/-! ### The smooth canonical base change over `T` -/

section CanonicalAbstract

variable {k : Type u} [Field k] [CharZero k] {V T U : Scheme.{u}} {sV : V ⟶ Spec (.of k)}
  {sT : T ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}

/-- The canonical base change formula for `p₀ : V ⟶ T` smooth and `β' : U ⟶ T` dominant, with
the structure morphisms of `V` and `U` as variables. The pull-backs along the two projections
of `V ×_T U` are arbitrary pull-backs. -/
private theorem canonical_abstract (p₀ : V ⟶ T) (β' : U ⟶ T) [Smooth p₀] [IsDominant β']
    (hV : p₀ ≫ sT = sV) (hU : β' ≫ sT = sU)
    [Mori.IsVariety k sT] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    [Mori.IsVariety k sV] [IsLocallyNoetherian V] [CompactSpace V] [IsNormal V]
    [Mori.IsVariety k sU] [IsLocallyNoetherian U] [CompactSpace U] [IsNormal U]
    [Mori.IsVariety k (pullback.fst p₀ β' ≫ sV)] [IsLocallyNoetherian (pullback p₀ β' : Scheme.{u})]
    [CompactSpace (pullback p₀ β' : Scheme.{u})] [IsNormal (pullback p₀ β' : Scheme.{u})]
    [LocallyOfFiniteType (β' ≫ sT)] [IsDominant (pullback.fst p₀ β')]
    [IsDominant (pullback.snd p₀ β')]
    (hT : IsSmoothScheme sT) (hVs : IsSmoothScheme sV) (hUs : IsSmoothScheme sU)
    {n l : ℕ} (hn : topologicalKrullDim V = n) (hl : topologicalKrullDim T = l)
    (hl' : topologicalKrullDim U = l) (Ω : RationalPluriForms sV n 1) (hΩ : Ω ≠ 0)
    (ω : RationalPluriForms sT l 1) (hαω : pullbackRationalPluriForms sT β' ω ≠ 0)
    (D' : Divisor U)
    (hBt : ∀ Z : irreducibleComponents U, β' (componentGenericPoint U Z) ∉ (divisorOfForm ω).supp)
    (hD' : (divisorOfForm ω).IsPullback β' hBt D')
    (PK PR : Divisor (pullback p₀ β' : Scheme.{u}))
    (hBK : ∀ Z : irreducibleComponents (pullback p₀ β' : Scheme.{u}),
      pullback.fst p₀ β' (componentGenericPoint _ Z) ∉ (divisorOfForm Ω).supp)
    (hBR : ∀ Z : irreducibleComponents (pullback p₀ β' : Scheme.{u}),
      pullback.snd p₀ β' (componentGenericPoint _ Z) ∉
        (divisorOfForm (pullbackRationalPluriForms sT β' ω) - D').supp)
    (hPK : (divisorOfForm Ω).IsPullback (pullback.fst p₀ β') hBK PK)
    (hPR : (divisorOfForm (pullbackRationalPluriForms sT β' ω) - D').IsPullback
      (pullback.snd p₀ β') hBR PR) :
    divisorOfForm (pullbackRationalPluriForms sV (pullback.fst p₀ β') Ω) = PK + PR := by
  subst hV hU
  have := divisorOfForm_pullbackRationalPluriForms_pullbackFst sT p₀ β' hT hVs hUs hn hl hl' Ω hΩ
    ω hαω
  have hcV : (divisorOfForm Ω).IsCartier := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hVs _
  have hcT : (divisorOfForm ω).IsCartier := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hT _
  have hcU : (divisorOfForm (pullbackRationalPluriForms sT β' ω) - D').IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hUs _
  rw [this, Divisor.IsPullback.pullback_eq hcV hPK, Divisor.IsPullback.pullback_eq hcT hD',
    Divisor.IsPullback.pullback_eq hcU hPR]

end CanonicalAbstract

/-! ### Open subschemes and isomorphisms of varieties -/

section VarietyAux

/-- A nonempty open subscheme of a variety, quasi-compact, is a variety. -/
private theorem isVariety_ι {k : Type u} [Field k] {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}
    (h : Mori.IsVariety k s) (O : Z.Opens) [Nonempty O] [CompactSpace O] :
    Mori.IsVariety k (O.ι ≫ s) := by
  have h' := (Mori.isVariety_iff k s).mp h
  haveI := h'.1; haveI := h'.2.1; haveI := h'.2.2.1
  exact (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance,
    (quasiCompact_iff_compactSpace _).mpr inferInstance⟩

/-- A variety structure composed with an isomorphism is a variety structure. -/
private theorem isVariety_comp_iso {k : Type u} [Field k] {A Z : Scheme.{u}}
    {s : Z ⟶ Spec (.of k)} (h : Mori.IsVariety k s) (e : A ⟶ Z) [IsIso e] :
    Mori.IsVariety k (e ≫ s) := by
  have h' := (Mori.isVariety_iff k s).mp h
  haveI := h'.1; haveI := h'.2.1; haveI := h'.2.2.1; haveI := h'.2.2.2
  haveI : Nonempty A := ⟨(inv e) (Classical.arbitrary Z)⟩
  haveI : IsIntegral A := isIntegral_of_isOpenImmersion e
  exact (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Open subsets of a compact locally Noetherian scheme are compact. -/
private theorem compactSpace_opens {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (O : Z.Opens) : CompactSpace O := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

end VarietyAux

/-! ### Assembling `ℝ`-Cartier pull-backs -/

section RCartier

variable {A B : Scheme.{u}} [IsLocallyNoetherian A] [IsNormal A] [IsLocallyNoetherian B]
  [IsNormal B]

private theorem isRCartierPullback_zero (f : B ⟶ A) : IsRCartierPullback f 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩

private theorem isRCartierPullback_add {f : B ⟶ A} {D₁ D₂ : RDivisor A} {G₁ G₂ : RDivisor B}
    (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback f D₂ G₂) :
    IsRCartierPullback f (D₁ + D₂) (G₁ + G₂) := by
  obtain ⟨m₁, r₁, L₁, L₁', hc₁, hD₁, hp₁, hG₁⟩ := h₁
  obtain ⟨m₂, r₂, L₂, L₂', hc₂, hD₂, hp₂, hG₂⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append L₁ L₂, Fin.append L₁' L₂', ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hc₁ i
    · simpa using hc₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hD₁, hD₂]
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hp₁ i
    · simpa using hp₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hG₁, hG₂]

private theorem isRCartierPullback_smul {f : B ⟶ A} {D : RDivisor A} {G : RDivisor B}
    (h : IsRCartierPullback f D G) (c : ℝ) : IsRCartierPullback f (c • D) (c • G) := by
  obtain ⟨m, r, L, L', hc, hD, hp, hG⟩ := h
  refine ⟨m, fun j => c * r j, L, L', hc, ?_, hp, ?_⟩
  · rw [hD, Finset.smul_sum]
    simp only [smul_smul]
  · rw [hG, Finset.smul_sum]
    simp only [smul_smul]

private theorem isRCartierPullback_single {f : B ⟶ A} {L : Divisor A} (hL : L.IsCartier)
    {L' : Divisor B}
    (hB : ∀ Z : irreducibleComponents B, f (componentGenericPoint B Z) ∉ L.supp)
    (hp : L.IsPullback f hB L') :
    IsRCartierPullback f (Divisor.toRDivisor L) (Divisor.toRDivisor L') :=
  ⟨1, fun _ => 1, fun _ => L, fun _ => L', fun _ => hL, by simp, fun _ => ⟨hB, hp⟩, by simp⟩

/-- Every `ℝ`-divisor all of whose prime components are Cartier has an `ℝ`-Cartier pull-back
along a dominant morphism from a compact integral scheme. -/
private theorem isRCartierPullback_exists [IsIntegral A] [IsIntegral B] [CompactSpace B]
    (f : B ⟶ A) [IsDominant f]
    (hc : ∀ P : MMP.Mori.PrimeDivisor A, Divisor.IsCartier (Finsupp.single P (1 : ℤ) : Divisor A))
    (D : RDivisor A) : ∃ G : RDivisor B, IsRCartierPullback f D G := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, isRCartierPullback_zero f⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨G₁, hG₁⟩ := h₁
    obtain ⟨G₂, hG₂⟩ := h₂
    exact ⟨G₁ + G₂, isRCartierPullback_add hG₁ hG₂⟩
  | single P b =>
    obtain ⟨L', hL'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant f (hc P)
    have hs := isRCartierPullback_single (hc P) _ hL'
    refine ⟨b • Divisor.toRDivisor L', ?_⟩
    have := isRCartierPullback_smul hs b
    convert this using 1
    ext Q
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor]
    change (Finsupp.single P b : MMP.Mori.PrimeDivisor A →₀ ℝ) Q =
      b * (((Finsupp.single P (1 : ℤ) : MMP.Mori.PrimeDivisor A →₀ ℤ) Q : ℤ) : ℝ)
    by_cases h : P = Q <;> simp [Finsupp.single_apply, h]

end RCartier

/-! ### Pull-backs of divisors restricted to an open subscheme -/

section PullbackOpen

/-- The pulled-back local equation `v_E(f^*_i φ)` is the order along `E` of the pull-back of the
corresponding rational function. -/
private theorem ordUnit_pullbackComponent_eq_ord_evalFF {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} [IsDominant f] {C : Divisor X}
    {hC : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ C.supp}
    {U : X.Opens} {φ : (RationalFunctions X)ˣ} (hφ : C.IsLocalEquation U φ)
    (E : MMP.Mori.PrimeDivisor Y) (hE : (E.support ∩ f ⁻¹ᵁ U).Nonempty)
    (Z : irreducibleComponents X) :
    E.ordUnit (pullbackComponent f hC hφ E.component (E.map_componentGenericPoint_mem f hE)) =
      Y.ord (functionFieldMap f
        (MMP.Threefold.Mori.Helpers.evalFF Z (φ : MMP.Mori.RationalFunctions X)))
        E.genericPoint := by
  classical
  have hZp := E.map_componentGenericPoint_mem f hE
  have hW := MMP.Mori.mem_pointComponent (f (MMP.Mori.componentGenericPoint Y E.component))
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZp (hC _) hW
  rw [MMP.Mori.pullbackComponent_eq hC hφ hZp hW a ha]
  set u := Units.map (f.stalkMap (MMP.Mori.componentGenericPoint Y E.component)).hom.toMonoidHom a
  let ψ : (MMP.Mori.RationalFunctions Y)ˣ :=
    (MMP.Mori.RationalFunctions.unitsEquiv Y).symm (Function.update 1 E.component u)
  have hψZ : (ψ : MMP.Mori.RationalFunctions Y) E.component = u := by
    simp [ψ, MMP.Mori.RationalFunctions.unitsEquiv]
  have h1 : E.ordUnit u = E.ord ψ := by
    rw [MMP.Mori.PrimeDivisor.ord_eq_ordUnit]
    congr 1
    exact (Units.ext hψZ).symm
  rw [h1, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  congr 1
  obtain rfl : Z = MMP.Mori.pointComponent (f (MMP.Mori.componentGenericPoint Y E.component)) :=
    Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
  change (Y.presheaf.stalkSpecializes _).hom ((ψ : MMP.Mori.RationalFunctions Y) E.component) =
    functionFieldMap f ((X.presheaf.stalkSpecializes _).hom
      ((φ : MMP.Mori.RationalFunctions X) _))
  rw [hψZ, ← ha]
  change _ = functionFieldMap f ((MMP.Mori.stalkToRationalFunctions X hW ≫
    X.presheaf.stalkSpecializes _).hom a)
  rw [MMP.Mori.stalkToRationalFunctions, TopCat.Presheaf.stalkSpecializes_comp]
  exact (MMP.Mori.functionFieldMap_algebraMap_stalk f
    (MMP.Mori.componentGenericPoint Y E.component) a.val).symm

/-- A divisor on `Y` whose restriction to an open `T` has a pull-back `D''` along `β' : U ⟶ T` has
the same pull-back along `β' ≫ T.ι`, even if it is not Cartier on all of `Y`. -/
private theorem isPullback_of_restrictOpen {Y U : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U]
    (T : Y.Opens) [Nonempty T] (β' : U ⟶ T.toScheme) [IsDominant β'] [IsDominant (β' ≫ T.ι)]
    (D : Divisor Y)
    {hB'' : ∀ Z : irreducibleComponents U, β' (componentGenericPoint U Z) ∉
      DivisorWithCoeffs.supp (D.restrictOpen T)}
    {D'' : Divisor U} (hD'' : Divisor.IsPullback β' (D.restrictOpen T) hB'' D'')
    (hB : ∀ Z : irreducibleComponents U, (β' ≫ T.ι) (componentGenericPoint U Z) ∉ D.supp) :
    D.IsPullback (β' ≫ T.ι) hB D'' := by
  haveI : IsDominant T.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty T
  intro O φ hφ E hE
  obtain ⟨Z0⟩ : Nonempty (irreducibleComponents Y) := ⟨MMP.Mori.pointComponent
    ((β' ≫ T.ι) E.genericPoint)⟩
  obtain ⟨ZT⟩ : Nonempty (irreducibleComponents T.toScheme) := ⟨MMP.Mori.pointComponent
    (β' E.genericPoint)⟩
  have hmem : E.genericPoint ∈ (β' ≫ T.ι) ⁻¹ᵁ O := (E.genericPoint_mem_iff _).mpr hE
  set g := MMP.Threefold.Mori.Helpers.evalFF Z0 (φ : MMP.Mori.RationalFunctions Y) with hgdef
  have hg : g ≠ 0 := (φ.isUnit.map _).ne_zero
  set gT := functionFieldMap T.ι g with hgT
  have hgT0 : gT ≠ 0 := (map_ne_zero _).mpr hg
  obtain ⟨φT, hφT⟩ := MMP.Positivity.exists_units_of_ne_zero hgT0
  have hlocT : Divisor.IsLocalEquation (D.restrictOpen T) (T.ι ⁻¹ᵁ O) φT := by
    intro Γ hΓ
    have hΓ' := Helpers_lem_bcv_model_dlt_lc.primeDivisorMap_support_inter_nonempty T Γ hΓ
    rw [DivisorWithCoeffs.coeff_restrictOpen, hφ _ hΓ', hφT Γ,
      MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
    have hc : MMP.Mori.PrimeDivisor.component (OpenWeilRestriction.primeDivisorMap T.ι Γ) = Z0 :=
      Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
    rw [hc, ← hgdef]
    exact (MMP.Positivity.ord_functionFieldMap_of_isIso T.ι Γ
      (OpenWeilRestriction.primeDivisorMap T.ι Γ)
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm g).symm
  have hmemT : β' E.genericPoint ∈ T.ι ⁻¹ᵁ O := hmem
  have h1 := MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hD'' hlocT E hmemT ZT
  have h2 := ordUnit_pullbackComponent_eq_ord_evalFF (C := D) (hC := hB) hφ E hE Z0
  rw [h1, h2, ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply β' T.ι g]
  have hφT0 : MMP.Threefold.Mori.Helpers.evalFF ZT (φT : MMP.Mori.RationalFunctions T.toScheme) ≠ 0 :=
    (φT.isUnit.map _).ne_zero
  have hsum := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := β') E (p := Fin 2)
    ![MMP.Threefold.Mori.Helpers.evalFF ZT (φT : MMP.Mori.RationalFunctions T.toScheme), gT]
    (by intro j; fin_cases j <;> simp [hφT0, hgT0]) ![1, -1] (by
      intro Γ _
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h3 := hφT Γ
      rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord] at h3
      have hc : Γ.component = ZT :=
        Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
      rw [hc] at h3
      rw [h3]
      ring)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_one, mul_one, mul_neg, Int.cast_neg] at hsum
  have : (U.ord (functionFieldMap β' (MMP.Threefold.Mori.Helpers.evalFF ZT
      (φT : MMP.Mori.RationalFunctions T.toScheme))) E.genericPoint : ℝ) =
      U.ord (functionFieldMap β' gT) E.genericPoint := by linarith
  exact_mod_cast this

end PullbackOpen

/-! ### Transport of pull-backs along an isomorphism -/

/-- If `D.IsPullback h P₀` and `ψ` is an isomorphism, the pull-back of `D` along `ψ ≫ h` is the
transport `ψ^* P₀` of `P₀`. -/
private theorem eq_comapDomain_of_isPullback {A B C : Scheme.{u}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A] [IsIntegral B] [IsLocallyNoetherian B]
    [IsNormal B] [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    (ψ : A ⟶ B) [IsIso ψ] (h : B ⟶ C) [IsDominant h] {D : Divisor C} (hD : D.IsCartier)
    {hBh : ∀ Z : irreducibleComponents B, h (componentGenericPoint B Z) ∉ D.supp}
    {P₀ : Divisor B} (hP₀ : D.IsPullback h hBh P₀)
    {hBψ : ∀ Z : irreducibleComponents A, (ψ ≫ h) (componentGenericPoint A Z) ∉ D.supp}
    {P : Divisor A} (hP : D.IsPullback (ψ ≫ h) hBψ P) :
    P = Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap ψ) P₀
      (OpenWeilRestriction.primeDivisorMap_injective ψ).injOn := by
  have hc0 : P₀.IsCartier := hP₀.isCartier hD
  have hψ := isPullback_comapDomain ψ hc0
  exact hP.eq hD (Divisor.IsPullback.comp hD hP₀ hψ hBψ)

/-! ### Orders of forms along an isomorphism -/

/-- The order along `E` of the pull-back of a form along `ψ ≫ h`, for an isomorphism `ψ`, is the
order along the corresponding prime divisor of the pull-back along `h`. -/
private theorem ordForm_comp_iso {k : Type u} [Field k] [CharZero k] {X' W W₀ : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [LocallyOfFiniteType sX'] [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral W₀] [IsLocallyNoetherian W₀] [IsNormal W₀]
    (ψ : W ⟶ W₀) [IsIso ψ]
    (h : W₀ ⟶ X') [IsDominant h]
    [LocallyOfFiniteType (h ≫ sX')] [LocallyOfFiniteType (ψ ≫ h ≫ sX')] {n : ℕ}
    (hX : topologicalKrullDim X' = n) (hW₀ : topologicalKrullDim W₀ = n)
    (hW : topologicalKrullDim W = n) (τ : RationalPluriForms sX' n 1)
    (E : MMP.Mori.PrimeDivisor W) :
    E.ordForm (pullbackRationalPluriForms sX' (ψ ≫ h) τ) =
      MMP.Mori.PrimeDivisor.ordForm (OpenWeilRestriction.primeDivisorMap ψ E)
        (pullbackRationalPluriForms sX' h τ) := by
  haveI : IsDominant ψ := inferInstance
  have hc := MMP.Flips.IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' (sX := sX') h ψ
    hX hW₀ hW τ
  rw [← hc]
  have hbij : Function.Bijective (functionFieldMap ψ) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion ψ ⊤ ⟨Classical.arbitrary _, trivial⟩
  have hd : letI := functionFieldAlgebra (h ≫ sX')
      (Algebra.trdeg k W₀.functionField).toNat = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sX') hW₀
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso ψ hbij hd E
    (OpenWeilRestriction.primeDivisorMap ψ E)
    (OpenWeilRestriction.genericPoint_primeDivisorMap ψ E).symm _

/-! ### Transport of the canonical base change identity along `W ≅ W₀` -/

section HeartTransport

variable {k : Type u} [Field k] [CharZero k] {X' U W W₀ : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}

/-- **Transport of the identity `div(pr^*τ) = pr^*K + g^*R` along an isomorphism `ψ : W ≅ W₀`.** -/
private theorem heart_transport [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] [LocallyOfFiniteType sX'] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [IsIntegral W₀] [IsLocallyNoetherian W₀] [IsNormal W₀] [CompactSpace W₀]
    [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U]
    (ψ : W ⟶ W₀) [IsIso ψ] (h : W₀ ⟶ X') [IsDominant h] (pr : W ⟶ X') [IsDominant pr]
    (hpr : ψ ≫ h = pr)
    (g₀ : W₀ ⟶ U) [IsDominant g₀] (g : W ⟶ U) (hg : ψ ≫ g₀ = g)
    [LocallyOfFiniteType (h ≫ sX')] [LocallyOfFiniteType (pr ≫ sX')]
    {n : ℕ} (hX : topologicalKrullDim X' = n) (hW₀ : topologicalKrullDim W₀ = n)
    (hW : topologicalKrullDim W = n) (τ : RationalPluriForms sX' n 1)
    (hKc : (divisorOfForm τ).IsCartier) (Rd : Divisor U) (hRc : Rd.IsCartier)
    {P₀K : Divisor W₀}
    {hB₀K : ∀ Z : irreducibleComponents W₀, h (componentGenericPoint W₀ Z) ∉
      (divisorOfForm τ).supp}
    (hP₀K : (divisorOfForm τ).IsPullback h hB₀K P₀K)
    {P₀R : Divisor W₀}
    {hB₀R : ∀ Z : irreducibleComponents W₀, g₀ (componentGenericPoint W₀ Z) ∉ Rd.supp}
    (hP₀R : Rd.IsPullback g₀ hB₀R P₀R)
    (hid : divisorOfForm (pullbackRationalPluriForms sX' h τ) = P₀K + P₀R)
    {PK PR : Divisor W}
    {hBK : ∀ Z : irreducibleComponents W, pr (componentGenericPoint W Z) ∉
      (divisorOfForm τ).supp}
    {hBR : ∀ Z : irreducibleComponents W, g (componentGenericPoint W Z) ∉ Rd.supp}
    (hPK : (divisorOfForm τ).IsPullback pr hBK PK) (hPR : Rd.IsPullback g hBR PR) :
    divisorOfForm (pullbackRationalPluriForms sX' pr τ) = PK + PR := by
  subst hpr hg
  haveI : LocallyOfFiniteType (ψ ≫ h ≫ sX') := ‹LocallyOfFiniteType ((ψ ≫ h) ≫ sX')›
  have hK := eq_comapDomain_of_isPullback ψ h hKc hP₀K hPK
  have hR := eq_comapDomain_of_isPullback ψ g₀ hRc hP₀R hPR
  ext E
  have h2 : (divisorOfForm (pullbackRationalPluriForms sX' h τ)) (OpenWeilRestriction.primeDivisorMap ψ E)
      = P₀K (OpenWeilRestriction.primeDivisorMap ψ E) + P₀R (OpenWeilRestriction.primeDivisorMap ψ E) := by
    rw [hid]; rfl
  rw [DivisorWithCoeffs.coeff_add, hK, hR]
  change _ = (Finsupp.comapDomain _ P₀K _) E + (Finsupp.comapDomain _ P₀R _) E
  rw [Finsupp.comapDomain_apply, Finsupp.comapDomain_apply, ← h2]
  exact ordForm_comp_iso ψ h hX hW₀ hW τ E

end HeartTransport

/-! ### The pull-back of the canonical divisor of the base -/

section DivisorData

variable {k : Type u} [Field k] [CharZero k] {Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}

/-- **The pull-back `α^* div_Y(ω)|_{U'}` and the ramification divisor.** For `T ⊆ Y_sm` and a
dominant morphism `β' : U ⟶ T` from a smooth variety of the same dimension, the divisor
`div_Y(ω)` has a pull-back `D''` along `β' ≫ T.ι` (which restricts to the pull-back of
`div_T(ω|_T)` along `β'`) and `div(β^*ω) - D''` is effective. -/
private theorem divisor_data [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] (hY : Mori.IsVariety k sY) (T : Y.Opens) [Nonempty T]
    (hT : T ≤ Mori.smoothLocus sY) [CompactSpace T]
    [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U] [CompactSpace U]
    (β' : U ⟶ T.toScheme) [IsDominant β'] [IsDominant (β' ≫ T.ι)]
    [LocallyOfFiniteType ((β' ≫ T.ι) ≫ sY)] (hsU : IsSmoothScheme ((β' ≫ T.ι) ≫ sY))
    {l : ℕ} (hl : topologicalKrullDim Y = l) (hUl : topologicalKrullDim U = l)
    (ω : RationalPluriForms sY l 1) (hω : ω ≠ 0)
    (hnv : pullbackRationalPluriForms sY (β' ≫ T.ι) ω ≠ 0) :
    ∃ D'' : Divisor U,
      (∀ hB : ∀ Z : irreducibleComponents U, (β' ≫ T.ι) (componentGenericPoint U Z) ∉
        (divisorOfForm ω).supp, (divisorOfForm ω).IsPullback (β' ≫ T.ι) hB D'') ∧
      (∀ hB : ∀ Z : irreducibleComponents U, β' (componentGenericPoint U Z) ∉
        (divisorOfForm (pullbackRationalPluriForms sY T.ι ω)).supp,
        (divisorOfForm (pullbackRationalPluriForms sY T.ι ω)).IsPullback β' hB D'') ∧
      pullbackRationalPluriForms (T.ι ≫ sY) β' (pullbackRationalPluriForms sY T.ι ω) =
        pullbackRationalPluriForms sY (β' ≫ T.ι) ω ∧
      0 ≤ divisorOfForm (pullbackRationalPluriForms sY (β' ≫ T.ι) ω) - D'' := by
  haveI hdomT : IsDominant T.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty T
  haveI : Mori.IsVariety k (T.ι ≫ sY) := isVariety_ι hY T
  haveI : LocallyOfFiniteType (T.ι ≫ sY) := ((Mori.isVariety_iff k _).mp inferInstance).2.2.1
  haveI : LocallyOfFiniteType (β' ≫ T.ι ≫ sY) := inferInstanceAs (LocallyOfFiniteType ((β' ≫ T.ι) ≫ sY))
  have hsT : IsSmoothScheme (T.ι ≫ sY) := isSmoothScheme_of_le_smoothLocus T hT
  have hlT : topologicalKrullDim T = l :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq (sX := sY) ⟨hY, ‹_›⟩ T).trans hl
  have hbijT : Function.Bijective (functionFieldMap T.ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective T
  have hdY : letI := functionFieldAlgebra sY
      (Algebra.trdeg k Y.functionField).toNat = l :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sY) hl
  have hωT0 : pullbackRationalPluriForms sY T.ι ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero T.ι hbijT hdY hω
  have hcomp := MMP.Flips.IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' (sX := sY) T.ι β'
    hl hlT hUl ω
  have hnvT : pullbackRationalPluriForms (T.ι ≫ sY) β' (pullbackRationalPluriForms sY T.ι ω) ≠ 0 := by
    rw [hcomp]; exact hnv
  have hcT : (divisorOfForm (pullbackRationalPluriForms sY T.ι ω)).IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsT _
  obtain ⟨D'', hD''⟩ := hcT.exists_isPullback
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant β' _)
  have hres : divisorOfForm (pullbackRationalPluriForms sY T.ι ω) =
      (divisorOfForm ω).restrictOpen T :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι T hl ω
  refine ⟨D'', ?_, fun hB => hD'', hcomp, ?_⟩
  · intro hB
    exact isPullback_of_restrictOpen T β' (divisorOfForm ω)
      (hB'' := Flips.map_componentGenericPoint_notMem_supp_of_isDominant β' _)
      (Divisor.IsPullback.of_eq (hB₂ := Flips.map_componentGenericPoint_notMem_supp_of_isDominant β' _)
        hres hD'') hB
  · have := effective_ramification (sT := T.ι ≫ sY) β' hsT hsU hlT hUl
      (pullbackRationalPluriForms sY T.ι ω) hωT0 hnvT D''
      (Flips.map_componentGenericPoint_notMem_supp_of_isDominant β' _) hD''
    rwa [hcomp] at this

end DivisorData




/-! ### The degree of a nonzero form on a variety birational to `X` -/

section DegreeBound

variable {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- Along a bijective map of fields, top forms map injectively. -/
private theorem topFormsMap_injective_of_bijective' {K K' : Type*} [Field K] [Field K']
    [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {d : ℕ}
    (h : Function.Bijective (algebraMap K K')) :
    Function.Injective (topFormsMap k K K' d) := by
  let e := RingEquiv.ofBijective (algebraMap K K') h
  letI : Algebra K' K := e.symm.toRingHom.toAlgebra
  have he : ∀ x, algebraMap K' K (algebraMap K K' x) = x := e.symm_apply_apply
  haveI : IsScalarTower k K' K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k K K' c, he]
  haveI : IsScalarTower K K' K := IsScalarTower.of_algebraMap_eq fun x => (he x).symm
  intro x y hxy
  have := congrArg (topFormsMap k K' K d) hxy
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp, MMP.Threefold.Mori.Helpers.topFormsMap_comp]
    at this
  have hid : ∀ z, topFormsMap k K K d z = z := fun z =>
    MMP.Mori.topFormsMap_eq_self (k := k) (RingHom.id K) (fun _ => rfl) z
  rwa [hid, hid] at this

/-- A nonzero rational `n`-form on `X` has degree `n ≤ trdeg_k k(X')` for a variety `X'`
birational to `X`. -/
private theorem le_trdeg_of_ne_zero [IsIntegral X] [IsIntegral X'] (μ : X' ⟶ X) [IsDominant μ]
    [LocallyOfFiniteType (μ ≫ sX)] (hbij : Function.Bijective (functionFieldMap μ)) {n : ℕ}
    (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) :
    letI := functionFieldAlgebra (μ ≫ sX)
    n ≤ (Algebra.trdeg k X'.functionField).toNat := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (μ ≫ sX)
  letI := functionFieldMapAlgebra μ
  haveI := isScalarTower_functionFieldMap sX μ
  let E : RationalPluriForms sX n 1 ≃ₗ[X.functionField] ⋀[X.functionField]^n Ω[X.functionField⁄k] :=
    PiTensorProduct.subsingletonEquiv (R := X.functionField)
      (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) 0
  have hx : E Ω ≠ 0 := fun h => hΩ (E.map_eq_zero_iff.mp h)
  haveI : Nontrivial (⋀[X'.functionField]^n Ω[X'.functionField⁄k]) :=
    ⟨⟨topFormsMap k X.functionField X'.functionField n (E Ω), 0, fun h =>
      hx (topFormsMap_injective_of_bijective' hbij (by rw [h, map_zero]))⟩⟩
  haveI := essFiniteType_functionField (sX := μ ≫ sX)
  haveI : Module.Finite X'.functionField Ω[X'.functionField⁄k] := inferInstance
  haveI : Module.Free X'.functionField Ω[X'.functionField⁄k] := inferInstance
  have hpos : 0 < Module.finrank X'.functionField (⋀[X'.functionField]^n Ω[X'.functionField⁄k]) :=
    Module.finrank_pos
  rw [exteriorPower.finrank_eq, finrank_kaehlerDifferential_eq_trdeg] at hpos
  exact not_lt.mp fun h => (Nat.choose_eq_zero_of_lt h).not_gt hpos |>.elim

/-- The pull-back of a nonzero top form along a birational morphism of varieties is nonzero. -/
private theorem pullbackRationalPluriForms_ne_zero_of_birational [IsIntegral X] [IsIntegral X']
    (μ : X' ⟶ X) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sX)]
    (hbij : Function.Bijective (functionFieldMap μ)) {n : ℕ}
    (hn : letI := functionFieldAlgebra (μ ≫ sX)
      (Algebra.trdeg k X'.functionField).toNat = n)
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) : pullbackRationalPluriForms sX μ Ω ≠ 0 := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (μ ≫ sX)
  letI := functionFieldMapAlgebra μ
  haveI := isScalarTower_functionFieldMap sX μ
  haveI := essFiniteType_functionField (sX := μ ≫ sX)
  have hfin : Module.finrank X'.functionField Ω[X'.functionField⁄k] = n :=
    (finrank_kaehlerDifferential_eq_trdeg k X'.functionField).trans hn
  haveI := nontrivial_exteriorPower_of_finrank_eq k X'.functionField hfin
  obtain ⟨ω', hω', -⟩ := exists_topForms_generator_of_free (k := k) (A := X'.functionField)
    (K := X'.functionField) hfin
  have hne : ω' ≠ 0 := by
    rintro rfl
    rw [Submodule.span_zero_singleton] at hω'
    exact bot_ne_top hω'
  have hl := exists_span_eq_top_of_bijective' (k := k) (d := n) hbij ⟨ω', hω', hne⟩
  exact pullbackForms_ne_zero_of_bijective (k := k) (K := X.functionField) (K' := X'.functionField)
    hbij hl hΩ

end DegreeBound

/-! ### The divisor clause -/

section DivisorClause

variable {k : Type u} [Field k] [CharZero k] {X' Y U : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {p : X' ⟶ Y}

/-- For the base change `W = X' ×_Y U` of a contraction `p` smooth over `T ⊆ Y_sm` along
`β : U ⟶ T ⊆ Y`, the pull-back `D''` of `div_Y(ω)` along `β` satisfies `0 ≤ div(β^*ω) - D''`,
and `div(pr^*τ) = pr^*div(τ) + g^*(div(β^*ω) - D'')` for pull-backs along the projections. -/
private theorem divisor_clause [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [LocallyOfFiniteType sX'] (hp : IsContraction k sY sX' p)
    (hsm : IsSmoothScheme sX')
    [IsDominant p] (T : Y.Opens) [Nonempty T] (hT : T ≤ Mori.smoothLocus sY)
    (hpT : ∀ x : X', p x ∈ T → x ∈ Mori.smoothLocus p)
    [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U] [CompactSpace U]
    (hU : Mori.IsVariety k sU) (hsU : IsSmoothScheme sU)
    (β' : U ⟶ T.toScheme) (β : U ⟶ Y) (hββ : β' ≫ T.ι = β) [IsDominant β] (hβ : β ≫ sY = sU)
    [IsIntegral (pullback p β : Scheme.{u})] [IsLocallyNoetherian (pullback p β : Scheme.{u})]
    [IsNormal (pullback p β : Scheme.{u})] [CompactSpace (pullback p β : Scheme.{u})]
    [IsDominant (pullback.fst p β)] [IsDominant (pullback.snd p β)]
    [LocallyOfFiniteType (pullback.fst p β ≫ sX')] [LocallyOfFiniteType (β ≫ sY)]
    {n l : ℕ} (hn : topologicalKrullDim X' = n) (hl : topologicalKrullDim Y = l)
    (hUl : topologicalKrullDim U = l) (hWn : topologicalKrullDim (pullback p β : Scheme.{u}) = n)
    (τ : RationalPluriForms sX' n 1) (hτ : τ ≠ 0)
    (ω : RationalPluriForms sY l 1) (hω : ω ≠ 0) (hnv : pullbackRationalPluriForms sY β ω ≠ 0) :
    ∃ D'' : Divisor U,
      (∀ hB : ∀ Z : irreducibleComponents U, β (componentGenericPoint U Z) ∉
        (divisorOfForm ω).supp, (divisorOfForm ω).IsPullback β hB D'') ∧
      0 ≤ divisorOfForm (pullbackRationalPluriForms sY β ω) - D'' ∧
      ∀ (PK PR : Divisor (pullback p β : Scheme.{u}))
        (hBK : ∀ Z : irreducibleComponents (pullback p β : Scheme.{u}),
          pullback.fst p β (componentGenericPoint _ Z) ∉ (divisorOfForm τ).supp)
        (hBR : ∀ Z : irreducibleComponents (pullback p β : Scheme.{u}),
          pullback.snd p β (componentGenericPoint _ Z) ∉
            (divisorOfForm (pullbackRationalPluriForms sY β ω) - D'').supp),
        (divisorOfForm τ).IsPullback (pullback.fst p β) hBK PK →
        (divisorOfForm (pullbackRationalPluriForms sY β ω) - D'').IsPullback
          (pullback.snd p β) hBR PR →
        divisorOfForm (pullbackRationalPluriForms sX' (pullback.fst p β) τ) = PK + PR := by
  subst hββ hβ
  haveI : CompactSpace T := compactSpace_opens T
  haveI hdomβ' : IsDominant β' := IsDominant.of_comp_of_isOpenImmersion β' T.ι
  obtain ⟨hv, hsmW, hlnW, hcsW⟩ := structure_props hp T hpT hU hsU β' rfl
  obtain ⟨hsmooth, hproper, hsurj, hN, hI⟩ := snd_props_of_isContraction hp T hpT β'
  obtain ⟨h1, h2, h3⟩ := restrict_props hp T hpT
  haveI := h1; haveI := h2; haveI := h3
  haveI hdomT : IsDominant T.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty T
  haveI : Mori.IsVariety k (T.ι ≫ sY) := isVariety_ι hp.isVariety_target T
  haveI : Nonempty (p ⁻¹ᵁ T) := by
    obtain ⟨u⟩ : Nonempty U := inferInstance
    haveI := surjective_of_isContraction hp
    obtain ⟨x, hx⟩ := (inferInstance : Surjective p).surj (T.ι (β' u))
    exact ⟨⟨x, by show p x ∈ T; rw [hx]; exact (β' u).2⟩⟩
  haveI : CompactSpace (p ⁻¹ᵁ T) := compactSpace_opens _
  haveI hvV : Mori.IsVariety k ((p ⁻¹ᵁ T).ι ≫ sX') := isVariety_ι hp.isVariety_source _
  haveI hdomV : IsDominant (p ⁻¹ᵁ T).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ T)
  obtain ⟨D'', hD''Y, hD''T, hcomp, hpos⟩ := divisor_data hp.isVariety_target T hT β' hsU hl hUl
    ω hω hnv
  refine ⟨D'', hD''Y, hpos, ?_⟩
  intro PK PR hBK hBR hPK hPR
  let e := (squareA p T β').isoPullback
  have he1 : e.hom ≫ pullback.fst p (β' ≫ T.ι) =
      pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι := (squareA p T β').isoPullback_hom_fst
  have he2 : e.hom ≫ pullback.snd p (β' ≫ T.ι) = pullback.snd (p ∣_ T) β' :=
    (squareA p T β').isoPullback_hom_snd
  have hfstψ : inv e.hom ≫ (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) =
      pullback.fst p (β' ≫ T.ι) := by rw [← he1]; simp
  have hsndψ : inv e.hom ≫ pullback.snd (p ∣_ T) β' = pullback.snd p (β' ≫ T.ι) := by
    rw [← he2]; simp
  haveI : Nonempty (pullback (p ∣_ T) β' : Scheme.{u}) :=
    ⟨(inv e.hom) (Classical.arbitrary (pullback p (β' ≫ T.ι) : Scheme.{u}))⟩
  haveI : IsIntegral (pullback (p ∣_ T) β' : Scheme.{u}) := isIntegral_of_isOpenImmersion e.hom
  haveI : IsLocallyNoetherian (pullback (p ∣_ T) β' : Scheme.{u}) :=
    isLocallyNoetherian_of_isOpenImmersion e.hom
  haveI : CompactSpace (pullback (p ∣_ T) β' : Scheme.{u}) :=
    ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso e.hom)))).symm.compactSpace
  haveI : IsNormal (pullback (p ∣_ T) β' : Scheme.{u}) :=
    IsNormal.of_smooth (pullback.snd (p ∣_ T) β')
  haveI : UniversallyOpen (p ∣_ T) := UniversallyOpen.of_flat _
  haveI hfd₀ : IsDominant (pullback.fst (p ∣_ T) β') :=
    isDominant_pullbackFst_of_isOpenMap (p ∣_ T) β' (Scheme.Hom.isOpenMap _)
  haveI hsd₀ : IsDominant (pullback.snd (p ∣_ T) β') := by
    rw [← he2]; infer_instance
  have hW₀ : topologicalKrullDim (pullback (p ∣_ T) β' : Scheme.{u}) = n :=
    ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso e.hom))).isHomeomorph.topologicalKrullDim_eq
      _).trans hWn
  have hVn : topologicalKrullDim (p ⁻¹ᵁ T) = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq (sX := sX')
      ⟨hp.isVariety_source, ‹_›⟩ (p ⁻¹ᵁ T)).trans hn
  have hTl : topologicalKrullDim T = l :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq (sX := sY)
      ⟨hp.isVariety_target, ‹_›⟩ T).trans hl
  have hbijV : Function.Bijective (functionFieldMap (p ⁻¹ᵁ T).ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _
  have hbijT : Function.Bijective (functionFieldMap T.ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective T
  have hdX : letI := functionFieldAlgebra sX'
      (Algebra.trdeg k X'.functionField).toNat = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX') hn
  have hdY : letI := functionFieldAlgebra sY
      (Algebra.trdeg k Y.functionField).toNat = l :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sY) hl
  have hΩ0 : pullbackRationalPluriForms sX' (p ⁻¹ᵁ T).ι τ ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero (p ⁻¹ᵁ T).ι hbijV hdX hτ
  have hωT0 : pullbackRationalPluriForms sY T.ι ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero T.ι hbijT hdY hω
  have hnvT : pullbackRationalPluriForms (T.ι ≫ sY) β' (pullbackRationalPluriForms sY T.ι ω)
      ≠ 0 := by rw [hcomp]; exact hnv
  have hsT : IsSmoothScheme (T.ι ≫ sY) := isSmoothScheme_of_le_smoothLocus T hT
  have hsV : IsSmoothScheme ((p ⁻¹ᵁ T).ι ≫ sX') :=
    isSmoothScheme_of_le_smoothLocus (p ⁻¹ᵁ T) (le_top.trans (show Mori.smoothLocus sX' = ⊤ from hsm).ge)
  have hVeq : (p ∣_ T) ≫ T.ι ≫ sY = (p ⁻¹ᵁ T).ι ≫ sX' := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hp.comp_eq]
  have hfsV : pullback.fst (p ∣_ T) β' ≫ ((p ⁻¹ᵁ T).ι ≫ sX') =
      e.hom ≫ (pullback.fst p (β' ≫ T.ι) ≫ sX') := by
    rw [← Category.assoc, ← he1, Category.assoc]
  haveI hvW₀ : Mori.IsVariety k (pullback.fst (p ∣_ T) β' ≫ ((p ⁻¹ᵁ T).ι ≫ sX')) := by
    rw [hfsV]; exact isVariety_comp_iso hv e.hom
  haveI hlftU : LocallyOfFiniteType (β' ≫ T.ι ≫ sY) :=
    inferInstanceAs (LocallyOfFiniteType ((β' ≫ T.ι) ≫ sY))
  haveI hvU : Mori.IsVariety k (β' ≫ T.ι ≫ sY) := hU
  have hKc : (divisorOfForm τ).IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm _
  have hΩc : (divisorOfForm (pullbackRationalPluriForms sX' (p ⁻¹ᵁ T).ι τ)).IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsV _
  have hRc : (divisorOfForm (pullbackRationalPluriForms sY (β' ≫ T.ι) ω) - D'').IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsU _
  obtain ⟨P₀K, hP₀K'⟩ := hΩc.exists_isPullback (f := pullback.fst (p ∣_ T) β')
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  obtain ⟨P₀R, hP₀R⟩ := hRc.exists_isPullback (f := pullback.snd (p ∣_ T) β')
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hRdeq : divisorOfForm (pullbackRationalPluriForms (T.ι ≫ sY) β'
      (pullbackRationalPluriForms sY T.ι ω)) - D'' =
      divisorOfForm (pullbackRationalPluriForms sY (β' ≫ T.ι) ω) - D'' := by
    rw [hcomp]; rfl
  have hcan := canonical_abstract (sV := (p ⁻¹ᵁ T).ι ≫ sX') (sT := T.ι ≫ sY)
    (sU := (β' ≫ T.ι) ≫ sY) (p ∣_ T) β' hVeq rfl hsT hsV hsU hVn hTl hUl
    (pullbackRationalPluriForms sX' (p ⁻¹ᵁ T).ι τ) hΩ0 (pullbackRationalPluriForms sY T.ι ω)
    hnvT D'' (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _) (hD''T _)
    P₀K P₀R (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _) hP₀K'
    (Divisor.IsPullback.of_eq hRdeq.symm hP₀R)
  haveI : LocallyOfFiniteType ((pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) ≫ sX') :=
    hvW₀.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι ≫ sX') :=
    hvW₀.toLocallyOfFiniteType
  have hcompV := MMP.Flips.IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' (sX := sX')
    (p ⁻¹ᵁ T).ι (pullback.fst (p ∣_ T) β') hn hVn hW₀ τ
  have hid : divisorOfForm (pullbackRationalPluriForms sX'
      (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) τ) = P₀K + P₀R := by
    rw [← hcompV]; exact hcan
  have hres : divisorOfForm (pullbackRationalPluriForms sX' (p ⁻¹ᵁ T).ι τ) =
      (divisorOfForm τ).restrictOpen (p ⁻¹ᵁ T) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι (p ⁻¹ᵁ T) hn τ
  have hK1 := Helpers_lem_bcv_model_dlt_lc.isPullback_ι_restrictOpen (p ⁻¹ᵁ T) hKc
  have hP₀K := Divisor.IsPullback.comp hKc hK1 (Divisor.IsPullback.of_eq
    (hB₂ := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp _ _) hres hP₀K')
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp _ _)
  haveI : IsDominant (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι) := inferInstance
  exact heart_transport (sX' := sX') (inv e.hom) (pullback.fst (p ∣_ T) β' ≫ (p ⁻¹ᵁ T).ι)
    (pullback.fst p (β' ≫ T.ι)) hfstψ (pullback.snd (p ∣_ T) β') (pullback.snd p (β' ≫ T.ι)) hsndψ
    hn hW₀ hWn τ hKc _ hRc hP₀K hP₀R hid hPK hPR

end DivisorClause

/-! ### The function field of the base change -/

/-- For `W = X' ×_Y U'`, the map `a ⊗ c ↦ (μ ∘ pr)^* a · g^* c` is a ring isomorphism
`k(X) ⊗_{k(Y)} k(Y') ≃ k(W)`. -/
private theorem functionField_iso {X X' Y Y' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    [IsIntegral Y] [IsIntegral Y'] {μ : X' ⟶ X} [IsDominant μ]
    (hμ : Function.Bijective (functionFieldMap μ)) {f : X ⟶ Y} [IsDominant f] {α : Y' ⟶ Y}
    [IsDominant α] [PerfectField Y.functionField]
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField)
    (U' : Y'.Opens) [Nonempty U'] [IsDominant U'.ι] [IsIntegral (pullback (μ ≫ f) (U'.ι ≫ α))]
    [IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ)]
    [IsDominant (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι)]
    [IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α))] :
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra α
    ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+*
        (pullback (μ ≫ f) (U'.ι ≫ α)).functionField,
      ∀ (a : X.functionField) (c : Y'.functionField),
        e (a ⊗ₜ c) = functionFieldMap (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) a *
          functionFieldMap (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) c := by
  haveI : IsDominant (μ ≫ f) := inferInstance
  haveI : IsDominant (U'.ι ≫ α) := inferInstance
  have hι : Function.Bijective (functionFieldMap U'.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion U'.ι ⊤ ⟨Classical.arbitrary U', trivial⟩
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra α
  letI := functionFieldMapAlgebra (μ ≫ f)
  letI := functionFieldMapAlgebra (U'.ι ≫ α)
  let e₁ : X.functionField ≃ₐ[Y.functionField] X'.functionField :=
    AlgEquiv.ofBijective
      { toRingHom := functionFieldMap μ
        commutes' := fun y => by
          change functionFieldMap μ (functionFieldMap f y) = functionFieldMap (μ ≫ f) y
          exact MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply μ f y } hμ
  let e₂ : Y'.functionField ≃ₐ[Y.functionField] (U'.toScheme).functionField :=
    AlgEquiv.ofBijective
      { toRingHom := functionFieldMap U'.ι
        commutes' := fun y => by
          change functionFieldMap U'.ι (functionFieldMap α y) = functionFieldMap (U'.ι ≫ α) y
          exact MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply U'.ι α y } hι
  haveI : Module.Finite Y.functionField (U'.toScheme).functionField :=
    haveI := hα
    Module.Finite.equiv e₂.toLinearEquiv
  haveI : IsDominant (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}) ≫
      pullback.fst (μ ≫ f) (U'.ι ≫ α)) := by
    rw [Category.id_comp]; infer_instance
  obtain ⟨hdom, e, he⟩ := core (X := X') (Y := Y) (Y' := U'.toScheme)
    (X' := (pullback (μ ≫ f) (U'.ι ≫ α)))
    (f := μ ≫ f) (α := U'.ι ≫ α) (Z := (pullback (μ ≫ f) (U'.ι ≫ α))) (𝟙 _) (𝟙 _)
    ‹_› (fun t _ => ⟨t, rfl⟩) rfl (by
      rw [Scheme.residueFieldMap_id]; exact Function.surjective_id)
  refine ⟨(Algebra.TensorProduct.congr e₁ e₂).toRingEquiv.trans e, fun a c => ?_⟩
  have h1 := he (functionFieldMap μ a) (functionFieldMap U'.ι c)
  haveI : IsDominant (pullback.snd (μ ≫ f) (U'.ι ≫ α)) := by rwa [Category.id_comp] at hdom
  simp only [Category.id_comp] at h1
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply _ μ,
    MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply _ U'.ι] at h1
  convert h1 using 1
  simp [e₁, e₂]

/-- `W = X' ×_Y U'` has the dimension of `X'`. -/
private theorem dim_pullback_eq {k : Type u} [Field k] [CharZero k] {X' Y Y' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsIntegral Y] [IsIntegral Y'] [LocallyOfFiniteType sX']
    {p : X' ⟶ Y} [IsDominant p] {α : Y' ⟶ Y} [IsDominant α] [PerfectField Y.functionField]
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField)
    (U' : Y'.Opens) [Nonempty U'] [IsDominant U'.ι] [IsIntegral (pullback p (U'.ι ≫ α))]
    [IsDominant (pullback.fst p (U'.ι ≫ α))]
    [LocallyOfFiniteType (pullback.fst p (U'.ι ≫ α) ≫ sX')] :
    topologicalKrullDim (pullback p (U'.ι ≫ α) : Scheme.{u}) = topologicalKrullDim X' := by
  have hι : Function.Bijective (functionFieldMap U'.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion U'.ι ⊤ ⟨Classical.arbitrary U', trivial⟩
  letI := functionFieldMapAlgebra p
  letI := functionFieldMapAlgebra α
  letI := functionFieldMapAlgebra (U'.ι ≫ α)
  let e₂ : Y'.functionField ≃ₐ[Y.functionField] (U'.toScheme).functionField :=
    AlgEquiv.ofBijective
      { toRingHom := functionFieldMap U'.ι
        commutes' := fun y => by
          change functionFieldMap U'.ι (functionFieldMap α y) = functionFieldMap (U'.ι ≫ α) y
          exact MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply U'.ι α y } hι
  haveI : Module.Finite Y.functionField (U'.toScheme).functionField :=
    haveI := hα
    Module.Finite.equiv e₂.toLinearEquiv
  haveI : IsDominant (𝟙 (pullback p (U'.ι ≫ α) : Scheme.{u}) ≫
      pullback.fst p (U'.ι ≫ α)) := by
    rw [Category.id_comp]; infer_instance
  obtain ⟨hdom, e, he⟩ := core (X := X') (Y := Y) (Y' := U'.toScheme)
    (X' := (pullback p (U'.ι ≫ α))) (f := p) (α := U'.ι ≫ α)
    (Z := (pullback p (U'.ι ≫ α))) (𝟙 _) (𝟙 _)
    ‹_› (fun t _ => ⟨t, rfl⟩) rfl (by
      rw [Scheme.residueFieldMap_id]; exact Function.surjective_id)
  letI := functionFieldMapAlgebra (pullback.fst p (U'.ι ≫ α))
  let eA : (X'.functionField ⊗[Y.functionField] (U'.toScheme).functionField) ≃ₐ[X'.functionField]
      (pullback p (U'.ι ≫ α) : Scheme.{u}).functionField :=
    { e with
      commutes' := fun a => by
        have h1 := he a 1
        simp only [Category.id_comp, map_one, mul_one] at h1
        exact h1 }
  haveI : Module.Finite X'.functionField
      (X'.functionField ⊗[Y.functionField] (U'.toScheme).functionField) := inferInstance
  have hfin : Module.Finite X'.functionField (pullback p (U'.ι ≫ α) : Scheme.{u}).functionField :=
    Module.Finite.equiv eA.toLinearEquiv
  exact MMP.Flips.IsSubLcOverGenericPoint.topologicalKrullDim_eq_of_finite_functionField'
    (sW := sX') (pullback.fst p (U'.ι ≫ α)) hfin

/-- **Smooth base change of a resolution over the generic locus.** Let `f : X ⟶ Y` be a dominant
morphism of integral schemes over a field of characteristic zero, `μ : X̃ ⟶ X` a birational
morphism from a smooth variety with `p = μ ≫ f` a contraction, `T° ⊆ Y_sm` an open over which `p`
is smooth, `α : Y' ⟶ Y` a proper, dominant, generically finite morphism of `k`-varieties from a
normal variety, and `U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open. Then `W'' = X̃ ×_Y U'` is a smooth
variety, `pr : W'' ⟶ X̃` is dominant, `g'' : W'' ⟶ U'` is smooth, proper and surjective,
`a ⊗ c ↦ (μ ∘ pr)^* a · g''^* c` is a ring isomorphism `k(X) ⊗_{k(Y)} k(Y') ≃ k(W'')`, and for a
non-zero rational `n`-form `Ω` on `X` (`n = dim X`), an `ℝ`-divisor `B̃` on `X̃` and a non-zero
rational top form `ω` on `Y`, the divisor `R'` with `α^* div_Y(ω)|_{U'} = div_{U'}(α^*ω) - R'` is
effective and `pr^*(div(μ^*Ω) + B̃) = div(pr^*μ^*Ω) + pr^*B̃ - g''^*R'`. -/
@[mmp "lem_cbf_discriminant_bad_locus_base_change"]
public theorem IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback {k : Type u}
    [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] {f : X ⟶ Y} [IsDominant f]
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {μ : X' ⟶ X} (hμ : IsBirationalMorphism μ)
    (hp : IsContraction k sY (μ ≫ sX) (μ ≫ f)) (hsm : IsSmoothScheme (μ ≫ sX))
    {T₀ : Y.Opens} (hT₀ : T₀ ≤ Mori.smoothLocus sY)
    (hpT : ∀ x : X', (μ ≫ f) x ∈ T₀ → x ∈ Mori.smoothLocus (μ ≫ f))
    {n : ℕ} (hn : topologicalKrullDim X = n) {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    (B' : RDivisor X')
    {Y' : Scheme.{u}} {sY' : Y' ⟶ Spec (.of k)} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (hY' : Mori.IsVariety k sY') {α : Y' ⟶ Y} [IsProper α] [IsDominant α]
    (hαs : α ≫ sY = sY')
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField)
    {U' : Y'.Opens} [Nonempty U'] [CompactSpace U'] (hU' : U' ≤ α ⁻¹ᵁ T₀ ⊓ Mori.smoothLocus sY') :
    haveI : IsDominant μ := hμ.isDominant
    haveI : LocallyOfFiniteType (μ ≫ sX) := hp.isVariety_source.toLocallyOfFiniteType
    haveI : IsDominant U'.ι := Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
    ∃ (hW : Mori.IsVariety k (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX))
      (_ : IsLocallyNoetherian (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}))
      (_ : IsNormal (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}))
      (_ : CompactSpace (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}))
      (_ : IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α)))
      (_ : IsDominant (pullback.snd (μ ≫ f) (U'.ι ≫ α))),
      IsSmoothScheme (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) ∧
      Smooth (pullback.snd (μ ≫ f) (U'.ι ≫ α)) ∧ IsProper (pullback.snd (μ ≫ f) (U'.ι ≫ α)) ∧
      Surjective (pullback.snd (μ ≫ f) (U'.ι ≫ α)) ∧
      (letI := functionFieldMapAlgebra f
       letI := functionFieldMapAlgebra α
       ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+*
           (pullback (μ ≫ f) (U'.ι ≫ α)).functionField,
         ∀ (a : X.functionField) (c : Y'.functionField),
           e (a ⊗ₜ c) = functionFieldMap (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) a *
             functionFieldMap (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) c) ∧
      ∀ (l : ℕ), topologicalKrullDim Y = l → ∀ ω : RationalPluriForms sY l 1, ω ≠ 0 →
        ∃ R' : Divisor U', 0 ≤ R' ∧
          (divisorOfForm ω).IsPullback (U'.ι ≫ α)
            (Flips.map_componentGenericPoint_notMem_supp_of_isDominant (U'.ι ≫ α) _)
            (divisorOfForm (pullbackRationalPluriForms sY (U'.ι ≫ α) ω) - R') ∧
          ∃ (B₁ G : RDivisor (pullback (μ ≫ f) (U'.ι ≫ α))),
            IsRCartierPullback (pullback.fst (μ ≫ f) (U'.ι ≫ α)) B' B₁ ∧
            IsRCartierPullback (pullback.snd (μ ≫ f) (U'.ι ≫ α)) (Divisor.toRDivisor R') G ∧
            IsRCartierPullback (pullback.fst (μ ≫ f) (U'.ι ≫ α))
              (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B')
              (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
                (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω))) +
                (B₁ - G)) := by
  haveI hμd : IsDominant μ := hμ.isDominant
  haveI : LocallyOfFiniteType (μ ≫ sX) := hp.isVariety_source.toLocallyOfFiniteType
  haveI hUd : IsDominant U'.ι :=
    Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  have hrange : Set.range (U'.ι ≫ α) ⊆ Set.range T₀.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hU' u.2).1
  let β' : U'.toScheme ⟶ T₀.toScheme := IsOpenImmersion.lift T₀.ι (U'.ι ≫ α) hrange
  have hβ' : β' ≫ T₀.ι = U'.ι ≫ α := IsOpenImmersion.lift_fac _ _ _
  haveI hβd : IsDominant (U'.ι ≫ α) := inferInstance
  haveI hβd' : IsDominant (β' ≫ T₀.ι) := by rw [hβ']; exact hβd
  haveI : IsDominant (μ ≫ f) := inferInstance
  have hY'v := hY'
  haveI : IsIntegral U' := inferInstance
  haveI : IsNormal U' := inferInstance
  have hU'sm : IsSmoothScheme (U'.ι ≫ sY') :=
    isSmoothScheme_of_le_smoothLocus (s := sY') U' (hU'.trans inf_le_right)
  have hU'v : Mori.IsVariety k (U'.ι ≫ sY') := by
    have h := (Mori.isVariety_iff k sY').mp hY'
    haveI := h.2.1; haveI := h.2.2.1
    exact (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance,
      (quasiCompact_iff_compactSpace _).mpr inferInstance⟩
  have hβs : (β' ≫ T₀.ι) ≫ sY = U'.ι ≫ sY' := by rw [hβ', Category.assoc, hαs]
  obtain ⟨hv, hsm', hln, hcs⟩ := structure_props (sU := U'.ι ≫ sY') hp T₀
    hpT hU'v hU'sm β' (by rw [← hβs, Category.assoc])
  obtain ⟨hsmooth, hproper, hsurj, hN, hI⟩ := snd_props_of_isContraction hp T₀ hpT β'
  obtain ⟨hfd, hsd⟩ := dominant_props hp T₀ hpT β'
  rw [hβ'] at hv hsm' hln hcs hfd hsd hsmooth hproper hsurj hN hI
  haveI := hI
  haveI := hfd
  haveI := hsd
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  haveI : IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) := inferInstance
  haveI : IsDominant (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) := inferInstance
  refine ⟨hv, hln, hN, hcs, hfd, hsd, hsm', hsmooth, hproper, hsurj,
    functionField_iso hμ.functionFieldMap_bijective hα U', ?_⟩
  intro l hl ω hω
  haveI hlftY' : LocallyOfFiniteType sY' := ((Mori.isVariety_iff k sY').mp hY').2.2.1
  haveI hlftY'' : LocallyOfFiniteType (α ≫ sY) := by rw [hαs]; exact hlftY'
  have hdimY' : topologicalKrullDim Y' = topologicalKrullDim Y :=
    MMP.Flips.IsSubLcOverGenericPoint.topologicalKrullDim_eq_of_finite_functionField'
      (sW := sY) α hα
  have hUl : topologicalKrullDim U' = l :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq (sX := sY') ⟨hY', ‹_›⟩ U').trans
      (hdimY'.trans hl)
  obtain ⟨d, hd⟩ := AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast (μ ≫ sX)
  have hbij := hμ.functionFieldMap_bijective
  have hdn : d = n := by
    haveI : Nonempty X' := inferInstance
    apply le_antisymm
    · obtain ⟨W, hWne, hW⟩ := hμ.exists_isOpenImmersion
      have h1 := AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen k X' (μ ≫ sX) (W : Set X')
        W.isOpen hWne
      have h2 := ((W.ι ≫ μ).isOpenEmbedding.isInducing).topologicalKrullDim_le
      rw [hd] at h1
      have h3 : ((d : ℕ) : WithBot ℕ∞) ≤ (n : ℕ) := by
        rw [← hn]; exact h1.le.trans h2
      exact_mod_cast h3
    · have h := le_trdeg_of_ne_zero (sX := sX) μ hbij Ω hΩ
      rw [toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := μ ≫ sX) hd] at h
      exact h
  have hn' : topologicalKrullDim X' = n := by rw [hd, hdn]
  have hdX' : letI := functionFieldAlgebra (μ ≫ sX)
      (Algebra.trdeg k X'.functionField).toNat = n := by
    rw [toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := μ ≫ sX) hn']
  have hτ : pullbackRationalPluriForms sX μ Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_birational μ hbij hdX' hΩ
  haveI hlftβ : LocallyOfFiniteType ((U'.ι ≫ α) ≫ sY) := by
    rw [Category.assoc, hαs]; exact ((Mori.isVariety_iff k _).mp hU'v).2.2.1
  have hnv : pullbackRationalPluriForms sY (U'.ι ≫ α) ω ≠ 0 :=
    MMP.Flips.IsSubLcOverGenericPoint.pullbackRationalPluriForms_ne_zero_of_dim_eq' (sX := sY)
      (U'.ι ≫ α) hl hUl hω
  haveI hlftfst : LocallyOfFiniteType (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) :=
    ((Mori.isVariety_iff k _).mp hv).2.2.1
  have hWn : topologicalKrullDim (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}) = n :=
    (dim_pullback_eq (sX' := μ ≫ sX) (p := μ ≫ f) hα U').trans hn'
  haveI : Nonempty T₀ := ⟨⟨α (Classical.arbitrary U').1, (hU' (Classical.arbitrary U').2).1⟩⟩
  obtain ⟨D'', hD''Y, hpos, hid⟩ := divisor_clause (sX' := μ ≫ sX) (sY := sY)
    (sU := U'.ι ≫ sY') (p := μ ≫ f) hp hsm T₀ hT₀ hpT hU'v hU'sm β' (U'.ι ≫ α) hβ'
    (by rw [Category.assoc, hαs]) hn' hl hUl hWn (pullbackRationalPluriForms sX μ Ω) hτ ω hω hnv
  have hKc : (divisorOfForm (pullbackRationalPluriForms sX μ Ω)).IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm _
  have hR'c : (divisorOfForm (pullbackRationalPluriForms sY (U'.ι ≫ α) ω) - D'').IsCartier :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hU'sm _
  refine ⟨divisorOfForm (pullbackRationalPluriForms sY (U'.ι ≫ α) ω) - D'', hpos, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact hD''Y _
  obtain ⟨PK, hPK⟩ := hKc.exists_isPullback
    (f := pullback.fst (μ ≫ f) (U'.ι ≫ α))
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  obtain ⟨PR, hPR⟩ := hR'c.exists_isPullback
    (f := pullback.snd (μ ≫ f) (U'.ι ≫ α))
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hKW := hid PK PR _ _ hPK hPR
  obtain ⟨B₁, hB₁⟩ := isRCartierPullback_exists (pullback.fst (μ ≫ f) (U'.ι ≫ α))
    (fun P => MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm _) B'
  refine ⟨B₁, Divisor.toRDivisor PR, hB₁, isRCartierPullback_single hR'c _ hPR, ?_⟩
  have h3 := isRCartierPullback_add (isRCartierPullback_single hKc _ hPK) hB₁
  have h4 : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
      (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω))) +
      (B₁ - Divisor.toRDivisor PR) = Divisor.toRDivisor PK + B₁ := by
    rw [hKW, map_add]; abel
  rw [h4]
  exact h3

end MMP.Flips
