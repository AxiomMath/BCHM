module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained

/-!
# Rationality of the lc threshold over a prime divisor

Let `f : X ⟶ Y` be a proper surjective morphism of normal varieties over a field `k` of
characteristic zero, `K_X` the canonical divisor `Mori.divisorOfForm Ω` of a nonzero rational top
form `Ω`, and `B` a `ℚ`-divisor on `X` with `K_X + B` `ℚ`-Cartier such that `(X, B)` is sub-lc over
the generic point of `Y`. For every prime divisor `P` of `Y` the lc threshold `λ_P` of `(X, B)`
over `P`, defined as `Flips.lcThresholdOver`, is a rational number.

Let `μ : X' ⟶ X` be a log resolution of `(X, B)` near the generic point of `P`, which exists by
`Flips.IsSubLcOverGenericPoint.exists_snc_resolution_near_primeDivisor`. By
`Flips.exists_isSubLcOver_add_smul_iff_of_isSNCDivisor` and
`Flips.IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le`, `λ_P` is the minimum of the numbers
`(1 - β_E) / m_E` over the prime divisors `E` of `X'` lying over the generic point of `P` with
`m_E > 0`, where `β_E` is the coefficient of `E` in the crepant pull-back of `K_X + B` (rational,
as `K_X + B` is `ℚ`-Cartier) and `m_E` is the coefficient of `E` in the pull-back of `P` (an
integer).

## Main results

* `Flips.IsSubLcOverGenericPoint.exists_rat_lcThresholdOver_eq`: `λ_P ∈ ℚ`.

## Implementation notes

* The `ℚ`-divisor `B` enters the threshold `Flips.lcThresholdOver` and the sub-lc condition
  `Flips.IsSubLcOverGenericPoint` as the `ℝ`-divisor `Mori.QDivisor.toRDivisor B`, and `K_X + B`
  being `ℚ`-Cartier is `(Mori.Divisor.toQDivisor K_X + B).IsQCartier`.
* Fujino and Mori [FujinoMori2000] work over `ℂ`; here `k` is any field of characteristic zero,
  where log resolutions exist. The base `Y` need not carry a `k`-structure: it is an integral,
  locally Noetherian, normal scheme. The normality of `X` is part of the sub-lc hypothesis.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-- A half-line `(-∞, λ]` cut out by finitely many affine constraints `β i + t * m i ≤ 1` with
rational data has rational endpoint. -/
private theorem rat_of_setOf_forall_eq_Iic {ι : Type*} (s : Finset ι) (c : ι → Prop)
    (β m : ι → ℝ) (hβ : ∀ i, ∃ q : ℚ, β i = q) (hm : ∀ i, ∃ q : ℚ, m i = q) (lam : ℝ)
    (h : {t : ℝ | ∀ i ∈ s, c i → β i + t * m i ≤ 1} = Set.Iic lam) :
    ∃ q : ℚ, lam = q := by
  by_contra hne'
  have hne : ∀ q : ℚ, lam ≠ q := fun q hq => hne' ⟨q, hq⟩
  have hlam : ∀ i ∈ s, c i → β i + lam * m i ≤ 1 := by
    have : lam ∈ {t : ℝ | ∀ i ∈ s, c i → β i + t * m i ≤ 1} := by rw [h]; exact le_rfl
    exact this
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i ∈ s, c i → β i + (lam + ε) * m i ≤ 1 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hc : c i
    · by_cases hmi : m i = 0
      · refine Filter.Eventually.of_forall fun ε => fun _ => ?_
        rw [hmi, mul_zero, add_zero]
        have := hlam i hi hc
        rwa [hmi, mul_zero, add_zero] at this
      · have hlt : β i + lam * m i < 1 := by
          refine lt_of_le_of_ne (hlam i hi hc) fun heq => ?_
          obtain ⟨q, hq⟩ := hβ i
          obtain ⟨r, hr⟩ := hm i
          rw [hr] at hmi heq
          apply hne ((1 - q) / r)
          have hr0 : (r : ℝ) ≠ 0 := hmi
          push_cast
          field_simp
          rw [hq] at heq
          linarith
        have hcont : ContinuousAt (fun ε : ℝ => β i + (lam + ε) * m i) 0 := by fun_prop
        have h0 : (fun ε : ℝ => β i + (lam + ε) * m i) 0 < 1 := by simpa using hlt
        have := hcont.eventually (gt_mem_nhds h0)
        exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds this).mono fun ε hε _ => hε.le
    · exact Filter.Eventually.of_forall fun ε hc' => absurd hc' hc
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hmem : lam + ε ∈ {t : ℝ | ∀ i ∈ s, c i → β i + t * m i ≤ 1} := hε
  rw [h] at hmem
  have : lam + ε ≤ lam := hmem
  have : (0 : ℝ) < ε := hεpos
  linarith

/-- The coefficients of an integral divisor `N` with `N = m G` as `ℚ`-divisors. -/
private theorem coeff_eq_of_toQDivisor_eq_smul'' {X : Scheme.{u}} {N : Divisor X} {G : QDivisor X}
    {m : ℕ} (hN : Divisor.toQDivisor N = (m : ℤ) • G) (Γ : MMP.Mori.PrimeDivisor X) :
    (N.coeff Γ : ℝ) = m * (G.coeff Γ : ℝ) := by
  have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hN
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at h1
  exact_mod_cast h1

/-- The crepant pull-back of a `ℚ`-Cartier `ℚ`-divisor has rational coefficients. -/
private theorem exists_rat_coeff_of_isRCartierPullback {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] (μ : X' ⟶ X) [IsDominant μ] {K : Divisor X} {B : QDivisor X}
    (hq : (Divisor.toQDivisor K + B).IsQCartier) {G : RDivisor X'}
    (hG : MMP.Flips.IsRCartierPullback μ
      (Divisor.toRDivisor K + QDivisor.toRDivisor B) G) (E : Mori.PrimeDivisor X') :
    ∃ q : ℚ, G.coeff E = q := by
  obtain ⟨m, hm, M, hM, hMc⟩ := hq.exists_pos
  obtain ⟨M', hM'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant μ hMc
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hG0 : MMP.Flips.IsRCartierPullback μ
      (Divisor.toRDivisor K + QDivisor.toRDivisor B) ((m : ℝ)⁻¹ • Divisor.toRDivisor M') := by
    refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => M, fun _ => M', fun _ => hMc, ?_,
      fun _ => ⟨_, hM'⟩, by simp⟩
    ext Γ
    have h2 := coeff_eq_of_toQDivisor_eq_smul'' hM Γ
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at h2
    rw [h2]
    push_cast
    field_simp
  rw [MMP.Flips.IsRCartierPullback.eq μ hG hG0]
  exact ⟨(m : ℚ)⁻¹ * (M'.coeff E : ℚ), by
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    push_cast
    rfl⟩

/-- **The threshold is rational for rational boundaries.** Let `f : X ⟶ Y` be a proper surjective
morphism from a normal variety `X` over a field of characteristic zero to an integral, locally
Noetherian, normal scheme `Y`, `Ω ≠ 0` a rational top form on `X` with `K_X = div_X(Ω)`, and `B` a
`ℚ`-divisor on `X` with `K_X + B` `ℚ`-Cartier such that `(X, B)` is sub-lc over the generic point
of `Y`. Then for every prime divisor `P` of `Y` the threshold `λ_P` of `(X, B)` over `P` is
rational. -/
@[mmp "lem_cbf_threshold_rational"]
public theorem exists_rat_lcThresholdOver_eq {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsProper f] [Surjective f]
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : QDivisor X)
    (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B))
    (P : Mori.PrimeDivisor Y) :
    ∃ q : ℚ, lcThresholdOver sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = q := by
  classical
  have hB' := hB
  obtain ⟨hKB', U₁, hU₁ne, hsub⟩ := hB'
  have hX : IsNormalVariety k sX := hsub.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := hsub.2.1
  obtain ⟨U₀, P₀, hU₀, hP₀c, hP₀P, X', hXi, hXl, hXn, μ, hμp, hμ, -, hXv, hXs, hrest⟩ :=
    exists_snc_resolution_near_primeDivisor f Ω hΩ (QDivisor.toRDivisor B) hB P
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  haveI : IsDominant f := inferInstance
  obtain ⟨B', P₀', G, hRC, ⟨hP₀', hpb⟩, hG, hBG, hPG, -, -⟩ := hrest
  have key := exists_isSubLcOver_add_smul_iff_of_isSNCDivisor hX f hΩ hK hKB' P hU₀ hP₀c hP₀P μ
    hμ hXv hXs B' P₀' G hRC ⟨hP₀', hpb⟩ hG hBG hPG
  have hrat : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀),
      ∃ q : ℚ, (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E = q := by
    intro E
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    obtain ⟨q, hq⟩ := exists_rat_coeff_of_isRCartierPullback μ hKB hRC
      (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)
    refine ⟨q - ((divisorOfForm (pullbackRationalPluriForms sX μ Ω)).coeff
      (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) : ℚ), ?_⟩
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor] at hq
    push_cast
    linarith
  have hset : {t : ℝ | ∀ E ∈ G.support,
      (f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
        f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) →
      (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1} =
      Set.Iic (lcThresholdOver sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P) := by
    ext t
    rw [Set.mem_setOf_eq, Set.mem_Iic, ← key t]
    exact mem_lcThresholdSet_iff_le f Ω hΩ (QDivisor.toRDivisor B) hB P t
  exact rat_of_setOf_forall_eq_Iic G.support _ _ _ hrat
    (fun E => ⟨(P₀'.coeff E : ℚ), by simp⟩) _ hset

end MMP.Flips.IsSubLcOverGenericPoint
