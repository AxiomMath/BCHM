module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback

/-!
# Discriminant coefficients of globally sub-klt fibrations are `< 1`

Let `k` be a field of characteristic zero, let `X` and `Y` be integral schemes over `k` with
structure morphisms `s_X : X ⟶ Spec k` and `s_Y : Y ⟶ Spec k`, and let `B` be a `ℚ`-divisor on
`X`. Let `f : (X, B) → Y`, with nonzero rational top form `Ω` on `X` and canonical divisor
`K_X = div_X(Ω)`, be a klt-trivial fibration (`IsKltTrivialFibration`) such that the log
discrepancy `a_ℓ(F, X, B)` (`IsLogDiscrepancy`) is positive for every divisor `F` of the function
field `k(X)` with nonempty centre on `X`. Let `W` be a normal variety with structure morphism
`s_W : W ⟶ Spec k`, let `σ : W ⟶ Y` be a proper birational morphism, and let
`f_W : (X_W, B'_W) → W` be the fibration induced by `σ` (`IsInducedFibration`), with
`ν_X : X_W ⟶ X` the induced morphism. Then every coefficient of the discriminant `B_W`
(`discriminant`) of `f_W` is `< 1`.

## Main results

* `IsKltTrivialFibration.discriminant_lt_one_of_isInducedFibration`: the coefficients of the
  discriminant of the fibration induced by a proper birational base change are `< 1`.

## Implementation notes

* The condition `a_ℓ(F, X, B) > 0` quantifies over every valuation `F` of `k(X)` and every value
  `b` with `IsLogDiscrepancy` for `F`; that relation already contains the requirement that `F`
  be a divisor with nonempty centre on `X`.
* As in `IsInducedFibration`, the structure morphism of `X_W` is `ν_X ≫ s_X`, its canonical
  divisor is the divisor of the pullback along `ν_X` of `Ω`, and the boundaries `B`, `B'_W` are
  `ℚ`-divisors, regarded as `ℝ`-divisors in the induced fibration and in the discriminant.
* That `σ` is a morphism of `k`-varieties is the equation `σ ≫ s_Y = s_W`. Dominance of `σ` and of
  `f_W` is not assumed: the first follows from birationality, the second from `f_W` being a
  contraction onto the integral scheme `W`.
* Ambro and Fujino–Mori work over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- The function field of the source of a birational morphism is finite over that of the
target. -/
private theorem moduleFinite_of_isBirationalMorphism {Y' Y : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Y'] (σ : Y' ⟶ Y) [IsDominant σ] (hσ : IsBirationalMorphism σ) :
    letI := functionFieldMapAlgebra σ
    Module.Finite Y.functionField Y'.functionField := by
  letI := functionFieldMapAlgebra σ
  have hs : Function.Surjective (Algebra.linearMap Y.functionField Y'.functionField) :=
    hσ.functionFieldMap_bijective.2
  exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField Y'.functionField) hs

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective'' {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- **Coefficients of a crepant boundary on a model of a model are `< 1`.** Let `ν : X' ⟶ X` be a
proper birational morphism of normal varieties over a perfect field, with `(X', B')` the crepant
pull-back of `(X, B)`, such that every log discrepancy over `(X, B)` is positive. If `μ : X'' ⟶ X'`
is a proper birational morphism from a normal variety and `B''` is the crepant boundary on `X''`,
then every coefficient of `B''` is `< 1`. -/
private theorem coeff_lt_one_of_model_of_model {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n)
    {B : RDivisor X}
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) B F b → 0 < b)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (νX : X' ⟶ X) [IsProper νX] [LocallyOfFiniteType (νX ≫ sX)]
    (hX' : IsNormalVariety k (νX ≫ sX)) (hνX : IsBirationalMorphism νX)
    {B' : RDivisor X'}
    (hRC1 : haveI : IsDominant νX := hνX.isDominant
      IsRCartierPullback νX (Divisor.toRDivisor (divisorOfForm Ω) + B)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B'))
    {X'' : Scheme.{u}} [IsIntegral X''] [IsLocallyNoetherian X''] [IsNormal X'']
    [CompactSpace X''] (μ : X'' ⟶ X') [IsProper μ] [LocallyOfFiniteType (μ ≫ νX ≫ sX)]
    (hX'' : IsNormalVariety k (μ ≫ νX ≫ sX)) (hμ : IsBirationalMorphism μ)
    {B'' : RDivisor X''}
    (hRC2 : haveI : IsDominant μ := hμ.isDominant
      haveI : IsDominant νX := hνX.isDominant
      IsRCartierPullback μ
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B')
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (νX ≫ sX) μ
          (pullbackRationalPluriForms sX νX Ω))) + B''))
    (E : Mori.PrimeDivisor X'') : B''.coeff E < 1 := by
  haveI : IsDominant νX := hνX.isDominant
  haveI : IsDominant μ := hμ.isDominant
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX)
    hK.topologicalKrullDim_eq
  have hΩ' : pullbackRationalPluriForms sX νX Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero νX
      hνX.functionFieldMap_bijective hd hΩ
  have hK' := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hX hΩ hK νX hX' hνX).1
  have hKB' : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hRC1).2
  have hd' := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := νX ≫ sX)
    hK'.topologicalKrullDim_eq
  have hΩ'' : pullbackRationalPluriForms (νX ≫ sX) μ (pullbackRationalPluriForms sX νX Ω) ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero μ
      hμ.functionFieldMap_bijective hd' hΩ'
  have hK'' := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hX' hΩ' hK' μ hX'' hμ).1
  have hKB'' : IsCartierCombination (Divisor.toRDivisor (divisorOfForm
      (pullbackRationalPluriForms (νX ≫ sX) μ (pullbackRationalPluriForms sX νX Ω))) + B'') :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hRC2).2
  have h1 := isDiscrepancy_divisorialValuation hX''
    (pullbackRationalPluriForms (νX ≫ sX) μ (pullbackRationalPluriForms sX νX Ω)) hΩ'' hK'' hKB''
    E
  let E₀ : ProperDivisorOver k (μ ≫ νX ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hX'' E, (inferInstance : IsProper (𝟙 X''))⟩
  have hval₀ : E₀.valuation = E.divisorialValuation := Valuation.ext fun x => by
    change E.divisorialValuation (functionFieldMap (𝟙 X'') x) = _
    rw [functionFieldMap_id_apply]
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX' hΩ' hK' hKB' μ hX'' hμ hRC2 hK'' E₀
    (-B''.coeff E)).2 (by rw [hval₀]; exact h1)
  let E₁ : ProperDivisorOver k (νX ≫ sX) :=
    ⟨⟨X'', μ, hX'', hμ, E⟩, inferInstance⟩
  have hval₁ : E₁.valuation = E₀.valuation.comap (functionFieldMap μ) := by
    rw [hval₀]; rfl
  have hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) + B) :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hRC1).1
  have h3 := (isDiscrepancy_comap_functionFieldMap_iff hX hΩ hK hKB νX hX' hνX hRC1 hK' E₁
    (-B''.coeff E)).2 (by rw [hval₁]; exact h2)
  have := hlog _ _ ⟨-B''.coeff E, h3, rfl⟩
  linarith

/-- The restriction of a sum of a divisor and a prime-supported one. -/
private theorem restrictOpen_toRDivisor_add_aux {Z : Scheme.{u}} (V : Z.Opens) (K : Divisor Z)
    (B : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + B) =
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen V K) + DivisorWithCoeffs.restrictOpen V B :=
  by
  ext E
  simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toRDivisor]

/-- A valuation is determined by its restriction along a surjective ring homomorphism. -/
private theorem valuation_eq_of_comap_eq_aux {K L : Type*} [Field K] [Field L] {φ : K →+* L}
    (hφ : Function.Surjective φ) {v w : Valuation L ℤᵐ⁰} (h : v.comap φ = w.comap φ) : v = w := by
  ext x
  obtain ⟨y, rfl⟩ := hφ x
  exact congrArg (fun u : Valuation K ℤᵐ⁰ => u y) h

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap_aux {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap_restrict_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
    [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isNormal
  have := hY.isLocallyNoetherian
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap_aux]
  rfl

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant_aux {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsDominant g] : Function.Surjective g := by
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hd : DenseRange g := IsDominant.denseRange (f := g)
  intro y
  have : Set.range g = Set.univ := by
    rw [← hc.closure_eq]; exact hd.closure_eq
  have hy : y ∈ Set.range g := this ▸ Set.mem_univ y
  exact hy

/-- **Sub-log-canonicity from positivity of all log discrepancies.** Let `ν : X' ⟶ X` be a proper
birational morphism of normal varieties over a perfect field, with `(X', B')` the crepant pull-back
of `(X, B)`, such that every log discrepancy over `(X, B)` is positive. Then for every morphism
`f' : X' ⟶ W`, `(X', B')` is sub-lc over the generic point of `W`. -/
private theorem isSubLcOverGenericPoint_of_forall_pos {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n)
    {B : RDivisor X}
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) B F b → 0 < b)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (νX : X' ⟶ X) [IsProper νX] [LocallyOfFiniteType (νX ≫ sX)]
    (hX' : IsNormalVariety k (νX ≫ sX)) (hνX : IsBirationalMorphism νX)
    {B' : RDivisor X'}
    (hRC1 : haveI : IsDominant νX := hνX.isDominant
      IsRCartierPullback νX (Divisor.toRDivisor (divisorOfForm Ω) + B)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B'))
    {W : Scheme.{u}} (f' : X' ⟶ W) :
    haveI : IsDominant νX := hνX.isDominant
    IsSubLcOverGenericPoint (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
      B' := by
  haveI : IsDominant νX := hνX.isDominant
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX)
    hK.topologicalKrullDim_eq
  have hΩ' : pullbackRationalPluriForms sX νX Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero νX
      hνX.functionFieldMap_bijective hd hΩ
  have hK' := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hX hΩ hK νX hX' hνX).1
  have hKB' : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hRC1).2
  have hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) + B) :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hRC1).1
  have hne : Nonempty (f' ⁻¹ᵁ (⊤ : W.Opens)) := ⟨⟨genericPoint X', trivial⟩⟩
  refine ⟨hKB', ⊤, hne, ?_⟩
  haveI : IsNoetherian X' := {}
  haveI hCV : CompactSpace (f' ⁻¹ᵁ (⊤ : W.Opens)) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : IsDominant (f' ⁻¹ᵁ (⊤ : W.Opens)).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsIntegral (f' ⁻¹ᵁ (⊤ : W.Opens)).toScheme := inferInstance
  unfold IsSubLcOver
  refine ⟨hX', hK', ?_, ?_⟩
  · have h1 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen
      (f' ⁻¹ᵁ (⊤ : W.Opens)) hKB'
    have h2 := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
      h1).2
    rw [restrictOpen_toRDivisor_add_aux] at h2
    exact h2
  · intro E hE F hF b hb
    have hcen : ((E.center : Set X') ∩ (f' ⁻¹ᵁ (⊤ : W.Opens))).Nonempty := by
      refine ⟨E.f E.E.genericPoint, ?_, hE⟩
      rw [ProperDivisorOver.center_eq_toDivisorOver_center,
        DivisorOver.center_eq_closure_genericPoint]
      exact subset_closure rfl
    obtain ⟨hY', hf', hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E _ hcen
    have hval := valuation_eq_comap_restrict_aux E.toDivisorOver (f' ⁻¹ᵁ (⊤ : W.Opens)) hY' hf' E'
      hE'
    have hFF : F = (ProperDivisorOver.mk ⟨_, E.f ∣_ (f' ⁻¹ᵁ (⊤ : W.Opens)), hY', hf', E'⟩
        (by haveI := E.isProper; infer_instance)).valuation :=
      valuation_eq_of_comap_eq_aux
        (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _).2 (hF.trans hval)
    rw [hFF] at hb
    have hb' := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX' hK' hKB' E _ hcen hY' hf' E'
      hE' b).1 hb
    obtain ⟨a, ha, rfl⟩ := hb'
    have ha' := (isDiscrepancy_comap_functionFieldMap_iff hX hΩ hK hKB νX hX' hνX hRC1 hK' E a).2
      ha
    have := hlog _ _ ⟨a, ha', rfl⟩
    linarith

/-- **Discriminant coefficients are `< 1` for globally sub-klt fibrations.** Let
`f : (X, B) → Y` be a klt-trivial fibration over a field of characteristic zero, with the form `Ω`
and the data `(r, φ, D)`, such that `a_ℓ(F, X, B) > 0` for every divisor `F` of `k(X)` with
nonempty centre on `X`, and let `σ : W ⟶ Y` be a proper birational morphism of `k`-varieties from a
normal variety `W`. If `f_W : (X_W, B'_W) → W`, with `ν_X : X_W ⟶ X`, is the fibration induced by
`σ`, then every coefficient of its discriminant `B_W`, computed with `K_{X_W} = div(ν_X^* Ω)`, is
`< 1`. -/
@[mmp "lem_cbf_discriminant_lt_one"]
public theorem IsKltTrivialFibration.discriminant_lt_one_of_isInducedFibration {k : Type u}
    [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) F b → 0 < b)
    {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (hW : IsNormalVariety k sW) {σ : W ⟶ Y} (hσs : σ ≫ sY = sW)
    [IsProper σ] (hσ : IsBirationalMorphism σ)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ W}
    {B' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor W}
    (hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νX f'
      (QDivisor.toRDivisor B') φ' D')
    (P : Mori.PrimeDivisor W) :
    discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
      (QDivisor.toRDivisor B') P < 1 := by
  classical
  haveI hσd : IsDominant σ := hσ.isDominant
  have hc : IsContraction k sY sX f := h.1
  have hX : IsNormalVariety k sX := h.2.1
  have hΩnz : Ω ≠ 0 := h.2.2.2.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := h.2.2.2.2.1
  have hα := moduleFinite_of_isBirationalMorphism σ hσ
  obtain ⟨hdomf', e', he'⟩ := hind.exists_ringEquiv_tensorProduct_functionField hc hα
  haveI := hdomf'
  obtain ⟨hpν, hsν, -⟩ := hind.isProper_surjective_finite_functionField hc hα
  haveI := hpν
  haveI : LocallyOfFiniteType νX := locallyOfFiniteType_of_comp νX sX
  obtain ⟨hZ, e, hν, hf', hRC, -⟩ := id hind
  have hcomm : νX ≫ f = f' ≫ σ := by
    rw [hν, hf']
    simp only [Category.assoc, pullback.condition]
  have hsX : f ≫ sY = sX := hc.comp_eq
  have hcontr : IsContraction k sW (νX ≫ sX) f' := by
    have h0 := hind.isContraction hc hW.1
    have h1 : f' ≫ sW = νX ≫ sX := by
      rw [← hσs, ← hsX, ← Category.assoc, ← hcomm, Category.assoc]
    rwa [h1] at h0
  haveI : IsProper f' := hcontr.isProper
  haveI : Surjective f' := ⟨surjective_of_isProper_of_isDominant_aux f'⟩
  have hX'v : IsNormalVariety k (νX ≫ sX) := ⟨hcontr.isVariety_source, inferInstance⟩
  have hbijν : Function.Bijective (functionFieldMap νX) := by
    refine ⟨(functionFieldMap νX).injective, fun x => ?_⟩
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra σ
    obtain ⟨t, rfl⟩ := e'.surjective x
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a c =>
      obtain ⟨d, rfl⟩ := hσ.functionFieldMap_bijective.2 c
      refine ⟨a * functionFieldMap f d, ?_⟩
      rw [he', map_mul,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply νX f d,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f' σ d,
        MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  have hbirν : IsBirationalMorphism νX :=
    isBirationalMorphism_of_functionFieldMap_bijective'' νX hbijν
  have hlog' : ∀ (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) F b → 0 < b := hlog
  have hsub := isSubLcOverGenericPoint_of_forall_pos hX hΩnz hK hlog' νX hX'v hbirν hRC f'
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX)
    hK.topologicalKrullDim_eq
  have hΩ' : pullbackRationalPluriForms sX νX Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero νX
      hbirν.functionFieldMap_bijective hd hΩnz
  have hK' := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hX hΩnz hK νX hX'v hbirν).1
  obtain ⟨U₀, P₀, hU₀, hP₀c, hP₀P, X'', hXi, hXl, hXn, μ, hμp, hμ, -, hXv, hXs, hrest⟩ :=
    IsSubLcOverGenericPoint.exists_snc_resolution_near_primeDivisor (sX := νX ≫ sX) f'
      (pullbackRationalPluriForms sX νX Ω) hΩ' (QDivisor.toRDivisor B') hsub P
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace X'' := QuasiCompact.compactSpace_of_compactSpace μ
  haveI : LocallyOfFiniteType (μ ≫ νX ≫ sX) := hXv.toLocallyOfFiniteType
  obtain ⟨B'', P₀', G, hRC2, ⟨hP₀', hpb⟩, hG, hBG, hPG, -, -⟩ := hrest
  have key := exists_isSubLcOver_add_smul_iff_of_isSNCDivisor hX'v f' hΩ' hK' hsub.1 P hU₀ hP₀c
    hP₀P μ hμ hXv hXs B'' P₀' G hRC2 ⟨hP₀', hpb⟩ hG hBG hPG
  have hβ : ∀ E ∈ G.support,
      (B''.restrictOpen ((μ ≫ f') ⁻¹ᵁ U₀)).coeff E < 1 := by
    intro E _
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact coeff_lt_one_of_model_of_model hX hΩnz hK hlog' νX hX'v hbirν hRC μ ⟨hXv, inferInstance⟩
      hμ hRC2 _
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ E ∈ G.support,
      (B''.restrictOpen ((μ ≫ f') ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1 := by
    rw [Filter.eventually_all_finset]
    intro E hE
    have hc : ContinuousAt (fun t : ℝ =>
        (B''.restrictOpen ((μ ≫ f') ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ)) 0 := by
      fun_prop
    have hlt : ∀ᶠ t in nhds (0 : ℝ),
        (B''.restrictOpen ((μ ≫ f') ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) < 1 :=
      hc.eventually_lt continuousAt_const (by simpa using hβ E hE)
    exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hmem := (key t).2 fun E hE _ => ht E hE
  have hle := (IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le f'
    (pullbackRationalPluriForms sX νX Ω) hΩ' (QDivisor.toRDivisor B') hsub P t).1 hmem
  have ht0' : 0 < t := ht0
  unfold discriminant
  linarith

end MMP.Flips
