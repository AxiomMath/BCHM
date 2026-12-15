module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Singularities.KawamataLogTerminalLogCanonical

/-!
# Log terminal models under numerical equivalence

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective complex varieties,
`(X, Δ)` and `(X, Δ')` pairs with `(X, Δ')` klt, and `μ > 0` a real number with
`K_X + Δ ≡_U μ (K_X + Δ')`. If `φ : X ⤏ Y` is a log terminal model of `K_X + Δ` over `U`, then
it is a log terminal model of `K_X + Δ'` over `U`.

On `Y`, which is `ℚ`-factorial, `φ_* N` is `ℝ`-Cartier for `N = (K_X + Δ) - μ (K_X + Δ')`, and
`φ_* N ≡_U 0`; so `K_Y + φ_* Δ' ≡_U μ⁻¹ (K_Y + φ_* Δ)` is nef over `U`. On a common resolution
`(W, p, q)` witnessing the negativity of `φ` for `K_X + Δ`, the divisor
`E' = p^* (K_X + Δ') - q^* (K_Y + φ_* Δ')` equals `μ⁻¹ E`, so the same resolution witnesses
negativity for `K_X + Δ'`; then `(Y, φ_* Δ')` is klt, hence dlt.

## Main results

* `RationalMap.IsLogTerminalModel.of_isWeilNumericallyEquivalentOver_smul`: a log terminal
  model of `K_X + Δ` is a log terminal model of `K_X + Δ'` when `K_X + Δ ≡_U μ (K_X + Δ')` with
  `μ > 0` and `(X, Δ')` klt.

## Implementation notes

The varieties are schemes over `Spec ℂ` through structure morphisms `s_X`, `s_Y`, `s_U`, with
`π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The data of `Y` (normality, quasi-projectivity,
`ℚ`-factoriality, projectivity of `π_Y`, the birational contraction) are part of
`RationalMap.IsLogTerminalModel`, as is the log canonicity of `(X, Δ)`. Lemma 3.6.9 of [BCHM]
also asks that `(X, Δ)` be klt and `Δ, Δ' ≥ 0`; neither is needed: the klt condition on `(X, Δ)`
is not used, and `Δ' ≥ 0` follows from `Δ'` being a boundary. The canonical divisor `K` of `X`,
of dimension `n`, is the same on both sides.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.9
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- A nonnegative multiple of a nef divisor plus a real multiple of a numerically trivial one is
nef. -/
private theorem isRelativelyNef_smul_add_smul_aux {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {g : X ⟶ Y} {A T : RDivisor X} {a : ℝ} (ha : 0 ≤ a) (hA : IsRelativelyNef k sX g A)
    (hT : IsNumericallyTrivialOver k sX g T) (c : ℝ) :
    IsRelativelyNef k sX g (a • A + c • T) := by
  obtain ⟨m, r, L, hL, hAeq, hnef⟩ := hA
  obtain ⟨⟨mT, rT, LT, hLT, hTeq⟩, -, hTn⟩ := hT
  have hTeq' : T = ∑ j, rT j • Divisor.toRDivisor (LT j) := by
    simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hTeq
  have hLL : ∀ j, (Fin.append L LT j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append L LT j).IsCartier)
      (fun i => by simpa using hL i) (fun i => by simpa using hLT i) j
  have hD : a • A + c • T =
      ∑ j, Fin.append (a • r) (c • rT) j • Divisor.toRDivisor (Fin.append L LT j) := by
    rw [hAeq, hTeq', Fin.sum_univ_add]
    simp [Finset.smul_sum, smul_smul]
  refine ⟨m + mT, Fin.append (a • r) (c • rT), Fin.append L LT, hLL, hD, fun C hC x hx => ?_⟩
  have hxA := isRIntersectionNumber_sum_mul_degreeOn A r L hL hAeq C
  have hxT := isRIntersectionNumber_sum_mul_degreeOn T rT LT hLT hTeq' C
  have hxT0 := hTn C hC mT rT LT _ 0 Fin.elim0 Fin.elim0 0 hxT (isRIntersectionNumber_zero C)
  have hlin := (IsRIntersectionNumber.eq_and_linear k sX C).2 A T r L rT LT _ _ a c hxA hxT
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx hlin, hxT0]
  have := hnef C hC _ hxA
  nlinarith

end Aux

/-- A quasi-projective complex variety is separated. -/
public theorem isSeparated_of_isQuasiProjectiveVariety {U : Scheme.{0}}
    {sU : U ⟶ Spec (.of ℂ)} (hUq : Mori.IsQuasiProjectiveVariety ℂ sU) : U.IsSeparated := by
  haveI := hUq.toIsVariety.toIsSeparated
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from sU]
  infer_instance

/-- Negativity of a birational contraction for `D` transfers to `D' = μ⁻¹ • D - μ⁻¹ • N` for
`μ > 0`, where `N` is numerically trivial over the base and `φ_* N` is `ℝ`-Cartier. -/
public theorem IsNegative.smul_add_smul
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y] [QuasiCompact sY]
    [LocallyOfFiniteType sY] [CompactSpace Y] [U.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D D' N : RDivisor X} {μ : ℝ}
    (hneg : IsNegative sX sY π πY φ D) (hXq : Mori.IsQuasiProjectiveVariety ℂ sX)
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) (hμ : 0 < μ)
    (hNt : IsNumericallyTrivialOver ℂ sX π N) (hN0 : IsWeilNumericallyEquivalentOver ℂ sX π N 0)
    (hφN : IsCartierCombination (Mori.RationalMap.transformDivisor φ N))
    (hD'N : D' = μ⁻¹ • D + (-μ⁻¹) • N)
    (hφD' : Mori.RationalMap.transformDivisor φ D' =
      μ⁻¹ • Mori.RationalMap.transformDivisor φ D +
        (-μ⁻¹) • Mori.RationalMap.transformDivisor φ N) :
    IsNegative sX sY π πY φ D' := by
  classical
  have hbc := hneg.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWln, hWn, pD, qD, hpD, hqD, hle, hexc, hstr⟩ :=
      hneg.exists_commonResolution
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
  have hdiff : (μ⁻¹ • pD + (-μ⁻¹) • pN) - (μ⁻¹ • qD + (-μ⁻¹) • qN) = μ⁻¹ • (pD - qD) := by
    rw [hpq', smul_sub]; abel
  have hpD' : IsRCartierPullback p D' (μ⁻¹ • pD + (-μ⁻¹) • pN) := by
    rw [hD'N]; exact IsRCartierPullback.smul_add_smul hpD hpN _ _
  have hqD' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D')
      (μ⁻¹ • qD + (-μ⁻¹) • qN) := by
    rw [hφD']; exact IsRCartierPullback.smul_add_smul hqD hqN _ _
  have hcoeff : ∀ G : Mori.PrimeDivisor W,
      (μ⁻¹ • (pD - qD)).coeff G ≠ 0 ↔ (pD - qD).coeff G ≠ 0 := fun G => by
    simp [hμ.ne']
  refine ⟨hbc, W, p, q, hpq, hWln, hWn, _, _, hpD', hqD', ?_, ?_, ?_⟩
  · rw [hdiff]
    exact smul_nonneg (inv_nonneg.2 hμ.le) hle
  · intro G hG
    rw [hdiff] at hG
    exact hexc G ((hcoeff G).1 hG)
  · intro G P hGP hP
    rw [hdiff]
    exact (hcoeff G).2 (hstr G P hGP hP)

/-- **Log terminal models under numerical equivalence.** Let `π : X ⟶ U` be a morphism of
quasi-projective complex varieties, `K` a canonical divisor of `X` and `μ > 0` with
`K + Δ ≡_U μ (K + Δ')`, where `(X, Δ')` is klt. If `φ : X ⤏ Y` is a log terminal model of
`K + Δ` over `U`, then `φ` is a log terminal model of `K + Δ'` over `U`. -/
@[mmp "lem_bcv_model_terminal_transfer"]
public theorem IsLogTerminalModel.of_isWeilNumericallyEquivalentOver_smul
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ Δ' : RDivisor X} {φ : X.RationalMap Y} {μ : ℝ}
    (hφ : IsLogTerminalModel sX sY π πY n K Δ φ) (hΔ' : IsKawamataLogTerminal sX n K Δ')
    (hμ : 0 < μ)
    (hN : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Δ)
      (μ • (Divisor.toRDivisor K + Δ'))) :
    IsLogTerminalModel sX sY π πY n K Δ' φ := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : RDivisor X, D = Divisor.toRDivisor K + Δ := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : RDivisor X, D' = Divisor.toRDivisor K + Δ' := ⟨_, rfl⟩
  obtain ⟨N, hND⟩ : ∃ N : RDivisor X, N = D - μ • D' := ⟨_, rfl⟩
  have hNt : IsNumericallyTrivialOver ℂ sX π N := by
    rw [hND, hD, hD']
    exact hN
  have hD'N : D' = μ⁻¹ • D + (-μ⁻¹) • N := by
    rw [hND]
    simp only [smul_sub, smul_smul, neg_smul, neg_mul, inv_mul_cancel₀ hμ.ne', one_smul]
    abel
  have hneg : IsNegative sX sY π πY φ D := by
    rw [hD]; exact hφ.isNegative
  have hnef0 : haveI : QuasiCompact sY :=
      hφ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
      IsRelativelyNef ℂ sY πY (Mori.RationalMap.transformDivisor φ D) := by
    rw [hD]; exact hφ.isRelativelyNef
  have hbc := hneg.isBirationalContractionOver
  have hYq' := hφ.isQuasiProjectiveVariety_target
  haveI : QuasiCompact sY := hYq'.toIsVariety.toQuasiCompact
  haveI : IsIntegral Y := hYq'.toIsVariety.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYq'.toIsVariety.toLocallyOfFiniteType
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hX : IsNormalVariety ℂ sX := hΔ'.1.isNormalVariety
  have hY : IsNormalVariety ℂ sY := ⟨hYq'.toIsVariety, inferInstance⟩
  haveI : U.IsSeparated := isSeparated_of_isQuasiProjectiveVariety hUq
  have hN0 : IsWeilNumericallyEquivalentOver ℂ sX π N 0 := by
    simpa only [IsWeilNumericallyEquivalentOver, sub_zero] using hNt
  have hφN : IsCartierCombination (Mori.RationalMap.transformDivisor φ N) :=
    hφ.isQFactorial_target.isCartierCombination _
  have hφN0 := IsBirationalContractionOver.isWeilNumericallyEquivalentOver_transformDivisor
    hXq hYq' hUq hπs hπYs hbc hN0 hφN
  have hT : IsNumericallyTrivialOver ℂ sY πY (Mori.RationalMap.transformDivisor φ N) := by
    simpa only [IsWeilNumericallyEquivalentOver, sub_zero] using hφN0
  have hs : ∀ (a : ℝ) (D₀ : RDivisor X),
      Mori.RationalMap.transformDivisor φ (a • D₀) = a • Mori.RationalMap.transformDivisor φ D₀ :=
    fun a D₀ => (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul a D₀
  have hφD' : Mori.RationalMap.transformDivisor φ D' =
      μ⁻¹ • Mori.RationalMap.transformDivisor φ D +
        (-μ⁻¹) • Mori.RationalMap.transformDivisor φ N := by
    rw [hD'N, map_add, hs, hs]
  have hnef : IsRelativelyNef ℂ sY πY (Mori.RationalMap.transformDivisor φ D') := by
    rw [hφD']
    exact isRelativelyNef_smul_add_smul_aux (inv_nonneg.2 hμ.le) hnef0 hT _
  have hneg' : IsNegative sX sY π πY φ D' :=
    hneg.smul_add_smul hXq hX hY hμ hNt hN0 hφN hD'N hφD'
  rw [hD'] at hneg' hnef
  have hnp' : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ') := by
    refine ⟨hneg'.isBirationalContractionOver, ?_⟩
    obtain ⟨W₁, p₁, q₁, h₁, hl, hn, a, b, c, d, e, f, -⟩ := hneg'.exists_commonResolution
    exact ⟨W₁, p₁, q₁, h₁, hl, hn, a, b, c, d, e, f⟩
  have hkltY := IsNonPositive.isKawamataLogTerminal_transformDivisor hnp' hΔ' hY
  exact ⟨hΔ'.isLogCanonical, hYq', hφ.isQFactorial_target, hneg',
    hkltY.isDivisoriallyLogTerminal, hnef⟩

end MMP.BCHM.RationalMap
