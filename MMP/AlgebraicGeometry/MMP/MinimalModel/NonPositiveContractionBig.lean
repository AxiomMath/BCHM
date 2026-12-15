module
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebra
public import MMP.AlgebraicGeometry.Divisor.PushforwardDivisorialSheafIso
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.FiberRankIsomorphismInvariant
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai

/-!
# Bigness under a non-positive birational contraction

For a birational contraction between normal varieties projective over a common base, an
$\mathbb{R}$-Cartier divisor on the source with respect to which the contraction is non-positive,
and whose pushforward is $\mathbb{R}$-Cartier, is big over the base if and only if its pushforward
is big over the base.

## Main results

* `BCHM.RationalMap.IsNonPositive.isBigOver_iff`: a divisor is big over the base if and only if
  its pushforward under a non-positive birational contraction is big over the base.

## Implementation notes

The projectivity of both structure morphisms to the base, the birational contraction over the
base and the $\mathbb{R}$-Cartier property of the divisor and of its pushforward are all part of
`BCHM.RationalMap.IsNonPositive`. Source and target are normal varieties over a field; their
quasi-projectivity is not needed. Of the base only separatedness is asked; the finiteness of its
dimension is part of the bigness predicate on both sides.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori Helpers_lem_voc_sections_non_positive Helpers_lem_voc_section_algebra_non_positive

/-- On a common model `W` of `φ : X ⤏ Y`, whose projections induce isomorphisms of function
fields, there is a field isomorphism `k(Y) ≃ k(X)` compatible with `φ`. -/
public theorem exists_functionField_ringHom_of_isInverse
    {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral W]
    (φ : X.RationalMap Y) (p : W ⟶ X) (q : W ⟶ Y) (h : X.RationalMap W) [IsDominant p]
    [IsDominant q] (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h)
    (hcomp : h.compHom q = φ) (hp : Function.Bijective (functionFieldMap p))
    (hq : Function.Bijective (functionFieldMap q)) :
    ∃ t : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) = φ.fromFunctionField ∧
        Function.Bijective t := by
  let ep : X.functionField ≃+* W.functionField := RingEquiv.ofBijective _ hp
  let t : Y.functionField →+* X.functionField := ep.symm.toRingHom.comp (functionFieldMap q)
  have htq : ∀ c, functionFieldMap p (t c) = functionFieldMap q c := fun c =>
    ep.apply_symm_apply _
  refine ⟨t, ?_, t.injective, fun x => ?_⟩
  · haveI : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hp
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))),
      specMap_functionFieldMap_fromFunctionField_of_isInverse' φ p q h hinv hcomp,
      ← Category.assoc, ← Spec.map_comp]
    have hcc : CommRingCat.ofHom t ≫ CommRingCat.ofHom (functionFieldMap p) =
        CommRingCat.ofHom (functionFieldMap q) := by
      ext c
      exact htq c
    rw [hcc, functionFieldMap_fromSpecStalk q]
  · obtain ⟨c, hc⟩ := hq.2 (functionFieldMap p x)
    exact ⟨c, hp.1 ((htq c).trans hc)⟩

/-- The relative generic ranks of the divisorial sheaves of `⌊mD⌋` and `⌊m φ_* D⌋` agree, given
a field isomorphism `t : k(Y) ≃ k(X)` compatible with `φ`. -/
public theorem IsNonPositive.relativeGenericRank_eq {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D) (t : Y.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (ht_bij : Function.Bijective t) (hpt : π (genericPoint X) = πY (genericPoint Y)) (m : ℕ) :
    relativeGenericRank π (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf =
      relativeGenericRank πY (DivisorWithCoeffs.roundDown
        ((m : ℝ) • Mori.RationalMap.transformDivisor φ D)).divisorialSheaf := by
  let τ : X.functionField ≃+* Y.functionField := (RingEquiv.ofBijective t ht_bij).symm
  have hτ : ∀ c : Y.functionField, τ (t c) = c := fun c =>
    (RingEquiv.ofBijective t ht_bij).symm_apply_apply c
  have hτ' : ∀ c : X.functionField, t (τ c) = c := fun c =>
    (RingEquiv.ofBijective t ht_bij).apply_symm_apply c
  obtain ⟨e⟩ := nonempty_iso_pushforward_divisorialSheaf π πY hpt _ _ τ
    (fun V r => by
      obtain ⟨c', h1, h2⟩ := (IsNonPositive.sectionAlgebra_transformDivisor hX hY hφ t ht V).2 r
      exact ⟨t c', h2, by rwa [hτ]⟩)
    (fun V c => by
      have := IsNonPositive.mem_divisorialSubmodule_roundDown_iff hX hY hφ t ht m V (τ c)
      rw [hτ'] at this
      exact this)
  unfold relativeGenericRank
  rw [hpt]
  exact Scheme.Modules.fiberRank_eq_of_iso e _

/-- **Bigness under a non-positive birational contraction.** If `φ : X ⤏ Y` is a
`D`-non-positive birational contraction over `U` of normal varieties, then `D` is big over `U`
if and only if `φ_* D` is big over `U`. -/
@[mmp "lem_bcv_model_big_transfer"]
public theorem IsNonPositive.isBigOver_iff {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D) :
    RDivisor.IsBigOver π D ↔
      RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor φ D) := by
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, hexc⟩ := hφ.exists_commonResolution
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hover := hφ.isBirationalContractionOver.isOver
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hpq : p ≫ π = q ≫ πY := comp_eq_comp_of_isOver φ p q h hinv hcomp hover
  have hpt : π (genericPoint X) = πY (genericPoint Y) := by
    have h1 : π (p (genericPoint W)) = πY (q (genericPoint W)) :=
      congrArg (fun f : W ⟶ U => f (genericPoint W)) hpq
    rwa [map_genericPoint_of_isDominant p, map_genericPoint_of_isDominant q] at h1
  have hfp : Function.Bijective (functionFieldMap p) :=
    hres.isBirationalMorphism_fst.functionFieldMap_bijective
  obtain ⟨t, ht, ht_bij⟩ := exists_functionField_ringHom_of_isInverse φ p q h hinv hcomp hfp
    hres.isBirationalMorphism_snd.functionFieldMap_bijective
  have hdim : topologicalKrullDim X = topologicalKrullDim Y := by
    haveI := hX.1
    haveI := hY.1
    haveI := hWp.1
    have hWq : q ≫ sY = p ≫ sX := hres.comp_eq_comp
    haveI : MMP.Mori.IsVariety k (q ≫ sY) := hWq ▸ hWp.1
    rw [MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hres.isBirationalMorphism_fst,
      MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hres.isBirationalMorphism_snd]
  have hdom : IsDominant π ↔ IsDominant πY := by
    rw [isDominant_iff_closure_genericPoint, isDominant_iff_closure_genericPoint, hpt]
  have hrank := IsNonPositive.relativeGenericRank_eq hX hY hφ t ht ht_bij hpt
  have hP := hφ.isBirationalContractionOver.isGrothendieckProjective
  have hPY := hφ.isBirationalContractionOver.isGrothendieckProjective_target
  unfold RDivisor.IsBigOver
  constructor
  · rintro ⟨-, hd, a, b, ha, hb, hlim⟩
    refine ⟨hPY, hdom.1 hd, a, b, by rwa [← hdim], hb, ?_⟩
    simpa only [hrank] using hlim
  · rintro ⟨-, hd, a, b, ha, hb, hlim⟩
    refine ⟨hP, hdom.2 hd, a, b, hdim.trans ha, hb, ?_⟩
    simpa only [hrank] using hlim

end MMP.BCHM.RationalMap
