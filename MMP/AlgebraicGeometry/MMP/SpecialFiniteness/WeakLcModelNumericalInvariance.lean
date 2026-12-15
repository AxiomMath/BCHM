module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
import MMP.AlgebraicGeometry.Positivity.RelativeNefSum

/-!
# Invariance of weak log canonical models under relative numerical equivalence

Let `U` be a projective variety over `ℂ`, `π : X ⟶ U` and `π_Y : Y ⟶ U` projective morphisms of
normal varieties with `Y` `ℚ`-factorial and canonical divisors `K_X`, `K_Y`, and `φ : X ⤏ Y` a
birational contraction over `U`. Let `(X, Δ)` and `(X, Δ')` be log canonical pairs with
`K_X + Δ'` numerically equivalent to `K_X + Δ` over `U`, written `K_X + Δ' ≡_U K_X + Δ`. If `φ`
is a weak log canonical model of `K_X + Δ` over `U`, then it is a weak log canonical model of
`K_X + Δ'` over `U`.

The divisor `N = Δ' - Δ` is `ℝ`-Cartier with `N ≡_U 0`. As `Y` is `ℚ`-factorial, the push-forward
`φ_* N` is `ℝ`-Cartier, hence `φ_* N ≡_U 0`, so `K_Y + φ_* Δ' = (K_Y + φ_* Δ) + φ_* N` is nef
over `U`. On a common resolution `p : W ⟶ X`, `q : W ⟶ Y` of `φ` the pull-backs `p^* N` and
`q^* φ_* N` agree, so `p^* (K_X + Δ') - q^* (K_Y + φ_* Δ') = p^* (K_X + Δ) - q^* (K_Y + φ_* Δ)`,
and `φ` is `(K_X + Δ')`-non-positive.

## Main results

* `IsWeakLogCanonicalModel.of_isWeilNumericallyEquivalentOver`: a weak log canonical model of
  `K_X + Δ` over `U` with `ℚ`-factorial target is a weak log canonical model of every log canonical
  `K_X + Δ'` with `K_X + Δ' ≡_U K_X + Δ`.

## Implementation notes

The varieties are `ℂ`-schemes with structure morphisms `sX`, `sY`, `sU`, and `π`, `π_Y` (written
`πY`) are morphisms over `ℂ`. The canonical divisor `K_X` is an explicit Weil divisor `K`, as in
`IsWeakLogCanonicalModel`. That `(X, Δ)` is log canonical, that `φ` is a birational contraction
over `U` and that `π`, `π_Y` are projective are all part of the hypothesis that `φ` is a weak log
canonical model of `K_X + Δ`. `ℚ`-factoriality of `Y` is `Fourfold.IsQFactorial`, and
`K_X + Δ' ≡_U K_X + Δ` is `Flips.IsWeilNumericallyEquivalentOver`.

The base `U` is only asked to be a projective variety: its normality is not used.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, J. Amer. Math. Soc. 23 (2010), §3.6
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **Weak log canonical models with `ℚ`-factorial target depend only on `K + Δ` up to `≡_U`.**
Let `U` be a projective variety over `ℂ`, `π : X ⟶ U` and `π_Y : Y ⟶ U` morphisms over `ℂ` with
`Y` `ℚ`-factorial, `K` a canonical divisor of `X` of dimension `n`, and `φ : X ⤏ Y` a weak log
canonical model of `K + Δ` over `U`. If `(X, Δ')` is log canonical and `K + Δ' ≡_U K + Δ`, then
`φ` is a weak log canonical model of `K + Δ'` over `U`. -/
@[mmp "lem_bsl_weak_numerical_transfer"]
public theorem IsWeakLogCanonicalModel.of_isWeilNumericallyEquivalentOver
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Y] [IsNormal Y]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {n : ℕ} {K : Divisor X} {Δ Δ' : RDivisor X}
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    (hYq : Fourfold.IsQFactorial sY)
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) (hΔ' : IsLogCanonical sX n K Δ')
    (hN : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Δ')
      (Divisor.toRDivisor K + Δ)) :
    IsWeakLogCanonicalModel sX sY π πY n K Δ' φ := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : RDivisor X, D = Divisor.toRDivisor K + Δ := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : RDivisor X, D' = Divisor.toRDivisor K + Δ' := ⟨_, rfl⟩
  obtain ⟨N, hND⟩ : ∃ N : RDivisor X, D' = D + N := ⟨D' - D, by abel⟩
  have hNt : IsNumericallyTrivialOver ℂ sX π N := by
    have h : D' - D = N := by rw [hND]; abel
    have hN' : IsNumericallyTrivialOver ℂ sX π (D' - D) := by
      rw [hD, hD']; exact hN
    rwa [h] at hN'
  have hnp : IsNonPositive sX sY π πY φ D := by
    rw [hD]; exact hφ.isNonPositive
  have hnef0 : haveI : QuasiCompact sY :=
      hφ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
      IsRelativelyNef ℂ sY πY (Mori.RationalMap.transformDivisor φ D) := by
    rw [hD]; exact hφ.isRelativelyNef
  have hbc := hnp.isBirationalContractionOver
  have hYq' := hφ.isQuasiProjectiveVariety_target
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective hπ
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : QuasiCompact sY := hYq'.toIsVariety.toQuasiCompact
  have hX : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hY : IsNormalVariety ℂ sY := ⟨hYq'.toIsVariety, inferInstance⟩
  haveI : U.IsSeparated := by
    haveI := hUp.toIsVariety.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  have hN0 : IsWeilNumericallyEquivalentOver ℂ sX π N 0 := by
    show IsNumericallyTrivialOver ℂ sX π (N - 0)
    rwa [sub_zero]
  have hφN : IsCartierCombination (Mori.RationalMap.transformDivisor φ N) :=
    hYq.isCartierCombination _
  have hφN0 := IsBirationalContractionOver.isWeilNumericallyEquivalentOver_transformDivisor
    hXq hYq' hUq hπ hπY hbc hN0 hφN
  have hT : IsNumericallyTrivialOver ℂ sY πY (Mori.RationalMap.transformDivisor φ N) := by
    have h : IsNumericallyTrivialOver ℂ sY πY (Mori.RationalMap.transformDivisor φ N - 0) := hφN0
    rwa [sub_zero] at h
  have hnef : IsRelativelyNef ℂ sY πY (Mori.RationalMap.transformDivisor φ D') := by
    rw [hND, map_add]
    exact hnef0.add hT.isRelativelyNef
  obtain ⟨W, p, q, hpq, hWln, hWn, pD, qD, hpD, hqD, hle, hexc⟩ :=
    hnp.exists_commonResolution
  haveI := hWln
  haveI := hWn
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨pN, hpN, -⟩ := existsUnique_isRCartierPullback p hNt.1
  obtain ⟨qN, hqN, -⟩ := existsUnique_isRCartierPullback q hφN
  have hpq' : pN = qN :=
    IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial hX hXq hY hbc hpq hN0
      hpN hqN
  have hdiff : pD + pN - (qD + qN) = pD - qD := by rw [hpq']; abel
  have hnp' : IsNonPositive sX sY π πY φ D' := by
    refine ⟨hbc, W, p, q, hpq, hWln, hWn, pD + pN, qD + qN, ?_, ?_, ?_, ?_⟩
    · have h := IsRCartierPullback.smul_add_smul hpD hpN 1 1
      rw [hND]
      simpa using h
    · have h := IsRCartierPullback.smul_add_smul hqD hqN 1 1
      rw [hND, map_add]
      simpa using h
    · rw [hdiff]; exact hle
    · intro G hG
      rw [hdiff] at hG
      exact hexc G hG
  rw [hD'] at hnp' hnef
  exact ⟨hΔ', hφ.isQuasiProjectiveVariety_target, hnp', hnef⟩

end MMP.BCHM.RationalMap
