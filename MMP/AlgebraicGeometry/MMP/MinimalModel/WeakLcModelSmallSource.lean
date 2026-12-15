module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Singularities.SmallBirationalAdjointPullback
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfLogDiscrepancy
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackValuation
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField

/-!
# Weak log canonical models precomposed with a small birational morphism

Let `π : X ⟶ U` be a morphism of normal projective varieties, `ν : X' ⟶ X` a projective
birational morphism from a normal projective variety which contracts no divisor (the image of
every prime divisor of `X'` is a prime divisor of `X`), and `K_{X'}` the canonical divisor of
`X'` with `ν_* K_{X'} = K_X`. If `ψ : X ⤏ Z` is a weak log canonical model of `K_X + Θ` over `U`,
then `ψ ∘ ν : X' ⤏ Z` is a weak log canonical model of `K_{X'} + ν⁻¹_* Θ` over `U`, for the
morphism `π ∘ ν : X' ⟶ U`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.toRationalMap_comp`: precomposing a weak log
  canonical model with a small projective birational morphism gives a weak log canonical model
  of the strict transform of the boundary.

## Implementation notes

The varieties are schemes over `Spec ℂ`, as in [BCHM]. The composite `ψ ∘ ν` is Mathlib's
`AlgebraicGeometry.Scheme.RationalMap.comp` of `ν.toRationalMap` with `ψ`, formed with the
dominance of the birational morphism `ν`; the strict transform `ν⁻¹_* Θ` is
`Flips.birationalInverseTransform`. That `ν(P')` is a prime divisor for every prime divisor `P'` of
`X'` is the condition that the birational transform `Mori.RationalMap.transformPrimeDivisor` of
`P'` under `ν` is not `none`, and `ν_* K_{X'}` is `Mori.RationalMap.transformDivisor`.

The structure morphisms are related by `ν ≫ s_X = s_{X'}`, `π ≫ s_U = s_X` and `π_Z ≫ s_U = s_Z`;
over `ℂ` these compatibilities are implicit in [BCHM]. Of the variety `U` only quasi-projectivity
is assumed. That `(X, Θ)` is log canonical, that `π` and `π_Z` are projective and that `ψ` is a
birational contraction over `U` are part of `BCHM.RationalMap.IsWeakLogCanonicalModel`. The
projectivity of `X` is not assumed: `X` is the image of the proper variety `X'` under the
surjective morphism `ν`, so it is proper, and it is quasi-projective since `π` is projective and
`U` is quasi-projective. The properness of `ν` follows from `X'` being projective and `X`
separated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Helpers

/-- If `ν : X' ⟶ X` is a proper birational morphism of normal varieties which sends every prime
divisor `E'` of `X'` onto a prime divisor, then `E'` is the unique prime divisor over its image
`P`, `ν` is a local isomorphism at its generic point, and the `P`-coefficients of `ν_* D` are the
`E'`-coefficients of `D`. -/
private theorem exists_primeDivisor_over {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    (E' : Mori.PrimeDivisor X') :
    ∃ P : Mori.PrimeDivisor X, ν E'.genericPoint = P.genericPoint ∧
      IsIso (ν.stalkMap E'.genericPoint) ∧
      ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X'),
        Mori.RationalMap.transformDivisor (X := X') ν.toRationalMap D P = D E' := by
  classical
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp (hne E')
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsIntegral X' := hX'.1.toIsIntegral
  have : IsReduced X' := inferInstance
  have : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of ℂ) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hEP : ν E'.genericPoint = P.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν E' P).mp hP
  obtain ⟨E, hE, hiso, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hX' hν P
  have hEE : E = E' := by
    have h1 := htr (Finsupp.single E' (1 : ℤ))
    rw [RationalMap.transformDivisor_single_of_eq_some hP] at h1
    by_contra hne'
    have h0 : (Finsupp.single E' (1 : ℤ)) E = 0 := by
      rw [Finsupp.single_apply, if_neg (fun h => hne' h.symm)]
    rw [h0] at h1
    simp at h1
  subst hEE
  exact ⟨P, hEP, hiso, htr⟩

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety ℂ sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety ℂ (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D) E = D P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

end Helpers

/-- **A weak log canonical model precomposed with a small birational morphism.** Let
`ν : X' ⟶ X` be a projective birational morphism from a normal projective variety over `ℂ` such
that `ν(P')` is a prime divisor for every prime divisor `P'` of `X'`, and `K'` a canonical
divisor of `X'` with `ν_* K' = K`. If `ψ : X ⤏ Z` is a weak log canonical model of `K + Θ` over
`U`, then `ψ ∘ ν` is a weak log canonical model of `K' + ν⁻¹_* Θ` over `U`, for `π ∘ ν`. -/
@[mmp "lem_bfm_weak_model_small_source"]
public theorem IsWeakLogCanonicalModel.toRationalMap_comp {X X' Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [Mori.IsQuasiProjectiveVariety ℂ sU]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [LocallyOfFiniteType sX'] [IsLocallyNoetherian Z] [IsNormal Z]
    (hX' : Mori.IsProjectiveVariety ℂ sX')
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπ : π ≫ sU = sX) (hπZ : πZ ≫ sU = sZ)
    {ν : X' ⟶ X} (hνs : ν ≫ sX = sX') (hνp : IsGrothendieckProjective ν)
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    {n : ℕ} {K : Divisor X} {K' : Divisor X'} (hK' : K'.IsCanonicalDivisor sX' n)
    (hK : Mori.RationalMap.transformDivisor ν.toRationalMap K' = K)
    {Θ : RDivisor X} {ψ : X.RationalMap Z}
    (hψ : IsWeakLogCanonicalModel sX sZ π πZ n K Θ ψ) :
    haveI := hν.isDominant
    IsWeakLogCanonicalModel sX' sZ (ν ≫ π) πZ n K' (birationalInverseTransform ν hν Θ)
      (ν.toRationalMap.comp ψ) := by
  classical
  haveI hνd := hν.isDominant
  subst hνs
  have hXn : IsNormalVariety ℂ sX := hψ.isLogCanonical.1.isNormalVariety
  have hX'v : AlgebraicGeometry.IsVariety ℂ (ν ≫ sX) := hX'.toIsVariety
  have hX'n : IsNormalVariety ℂ (ν ≫ sX) := ⟨hX'v, inferInstance⟩
  have hbc := hψ.isNonPositive.isBirationalContractionOver
  have hπproj : IsGrothendieckProjective π := hbc.isGrothendieckProjective
  have hπZproj : IsGrothendieckProjective πZ := hbc.isGrothendieckProjective_target
  have hUv : AlgebraicGeometry.IsVariety ℂ sU :=
    ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).1
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : IsProper ν := hνp.isProper
  have hνπ : IsGrothendieckProjective (ν ≫ π) := MMP.isProjective_comp hνp hπproj
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := ((isQuasiProjectiveVariety_iff ℂ sZ).1 hZq).1
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sX := hXn.1.toIsSeparated
  haveI : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩
  have hX'q : Mori.IsQuasiProjectiveVariety ℂ (ν ≫ sX) := by
    refine Mori.IsQuasiProjectiveVariety.of_isGrothendieckProjective (V := U) (sV := sU)
      inferInstance hνπ ?_
    rw [Category.assoc, hπ]
  have hνbc : IsBirationalContractionOver (ν ≫ π) π ν.toRationalMap := by
    have hover : MMP.Flips.RationalMap.IsOver (ν ≫ π) π ν.toRationalMap := by
      rw [MMP.Flips.RationalMap.IsOver, Scheme.Hom.toRationalMap,
        ← Scheme.RationalMap.compHom_toRationalMap]
      rfl
    have hcodim := isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hX'n hπproj hover
    have hnotinv : ∀ F, ¬ MMP.Flips.RationalMap.IsInverseExceptional ν.toRationalMap F := by
      intro F hF
      obtain ⟨E, hE, -, -⟩ :=
        MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hXn hX'n hν F
      exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν E F).2 hE)
    exact ⟨hνπ, hπproj, hν, hover, hcodim, hnotinv⟩
  have hcomp : IsBirationalContractionOver (ν ≫ π) πZ (ν.toRationalMap.comp ψ) :=
    hνbc.comp hbc hX'n
  have hpb : IsRCartierPullback ν (Divisor.toRDivisor K + Θ)
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) :=
    isRCartierPullback_add_birationalInverseTransform hXn hX'n hν hne hK
      hψ.isLogCanonical.2.2.1
  have hpush : Mori.RationalMap.transformDivisor ν.toRationalMap
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) =
        Divisor.toRDivisor K + Θ :=
    transformDivisor_of_isRCartierPullback hXn hX'n hν hpb
  have hpush' : Mori.RationalMap.transformDivisor (ν.toRationalMap.comp ψ)
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) =
        Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Θ) := by
    rw [IsBirationalContractionOver.transformDivisor_comp hX'n hXn hZn hνbc hbc, hpush]
  have hνΓ : Mori.RationalMap.transformDivisor ν.toRationalMap
      (birationalInverseTransform ν hν Θ) = Θ := by
    refine Finsupp.ext fun P => ?_
    obtain ⟨E, hE, -, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hXn hX'n hν P
    rw [htr]
    exact coeff_birationalInverseTransform_of_map_eq hXn Θ hX'n hν E P hE
  have hKY : Mori.RationalMap.transformDivisor (ν.toRationalMap.comp ψ) K' =
      Mori.RationalMap.transformDivisor ψ K := by
    rw [IsBirationalContractionOver.transformDivisor_comp hX'n hXn hZn hνbc hbc, hK]
  have hΓY : Mori.RationalMap.transformDivisor (ν.toRationalMap.comp ψ)
      (birationalInverseTransform ν hν Θ) = Mori.RationalMap.transformDivisor ψ Θ := by
    rw [IsBirationalContractionOver.transformDivisor_comp hX'n hXn hZn hνbc hbc, hνΓ]
  have hcoef : ∀ E' : Mori.PrimeDivisor X', ∃ P : Mori.PrimeDivisor X,
      ν E'.genericPoint = P.genericPoint ∧ IsIso (ν.stalkMap E'.genericPoint) ∧
        (birationalInverseTransform ν hν Θ) E' = Θ P := fun E' => by
    obtain ⟨P, hEP, hiso, -⟩ := exists_primeDivisor_over hXn hX'n hν hne E'
    exact ⟨P, hEP, hiso, coeff_birationalInverseTransform_of_map_eq hXn Θ hX'n hν E' P hEP⟩
  have hlv : IsLogVariety ℂ (ν ≫ sX) (birationalInverseTransform ν hν Θ) := by
    refine ⟨hX'n, fun E' => ?_⟩
    obtain ⟨P, -, -, hc⟩ := hcoef E'
    have := hψ.isLogCanonical.1.isBoundary P
    have hc' : (birationalInverseTransform ν hν Θ).coeff E' = Θ.coeff P := hc
    rw [hc']
    exact this
  have hKΓ : IsCartierCombination (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) := by
    obtain ⟨m, r, L, L', hL, -, hpbj, hG⟩ := hpb
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpbj j).choose_spec (hL j),
      by simpa only [toRDivisor_eq_mapCoeffs] using hG⟩
  have hlc : IsLogCanonical (ν ≫ sX) n K' (birationalInverseTransform ν hν Θ) := by
    refine ⟨hlv, hK', hKΓ, fun F hF a ha => ?_⟩
    have h1 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq ν hν hXn
      hψ.isLogCanonical.2.1 hK' hK hpb hF a).mpr ha
    exact hψ.isLogCanonical.2.2.2 _ h1.2.2.1 a h1
  have hlogpair : IsLogPair (ν ≫ sX) (birationalInverseTransform ν hν Θ) := by
    refine ⟨hX'n, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun E' => ?_, n, K', hK', hKΓ⟩
    exact (hlv.isBoundary E').1
  have hnef : IsRelativelyNef ℂ sZ πZ (Mori.RationalMap.transformDivisor
      (ν.toRationalMap.comp ψ)
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ)) := by
    rw [hpush']
    exact hψ.isRelativelyNef
  obtain ⟨θ, hθ⟩ := hbc.isBirational.exists_functionField_ringHom
  have hθ' : Spec.map (CommRingCat.ofHom ((functionFieldMap ν).comp θ)) ≫
      Z.fromSpecStalk (genericPoint Z) = (ν.toRationalMap.comp ψ).fromFunctionField := by
    have e : Spec.map (CommRingCat.ofHom ((functionFieldMap ν).comp θ)) =
        Spec.map (CommRingCat.ofHom (functionFieldMap ν)) ≫
          Spec.map (CommRingCat.ofHom θ) := by
      rw [← Spec.map_comp]; rfl
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap_comp ν ψ, e,
      Category.assoc, hθ]
  have hnp : IsNonPositive (ν ≫ sX) sZ (ν ≫ π) πZ (ν.toRationalMap.comp ψ)
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) := by
    refine (isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le sU hX'q hZq
      (by rw [Category.assoc, hπ]) hπZ hcomp hK' hlogpair hnef ((functionFieldMap ν).comp θ)
      hθ').2 ?_
    intro F' _ a b ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨P, hEP, hiso, -⟩ := exists_primeDivisor_over hXn hX'n hν hne F'
    have hval : F'.divisorialValuation.comap (functionFieldMap ν) = P.divisorialValuation :=
      F'.divisorialValuation_comap_functionFieldMap_of_isIso ν P hEP
    have hd := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq ν hν hXn
      hψ.isLogCanonical.2.1 hK' hK hpb ha₀.2.2.1 a₀).mpr ha₀
    rw [hval] at hd
    have haP : IsLogDiscrepancy sX n K Θ P.divisorialValuation (1 + a₀) := ⟨a₀, hd, rfl⟩
    have hvalθ : F'.divisorialValuation.comap ((functionFieldMap ν).comp θ) =
        P.divisorialValuation.comap θ := by
      rw [← hval]; rfl
    rw [hvalθ, hKY, hΓY] at hb
    exact hψ.isNonPositive.le_of_isLogDiscrepancy θ hθ haP hb
  exact ⟨hlc, hZq, hnp, hnef⟩

end MMP.BCHM.RationalMap
