module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Existence
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Continuity
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.EndTime
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.StartTime
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.RSupport
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.GammaSupport
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.GammaNegativePart
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.NoCommonComponents
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Transfer
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Reduction of non-vanishing to a purely log terminal pair

Let `X` be a smooth projective complex variety of dimension `n ≥ 1` and `Δ = A + B` with `A ≥ 0`
an ample `ℚ`-divisor and `B ≥ 0`, such that `(X, Δ)` is a log smooth log pair whose coefficients
are all smaller than `1` and `K_X + Δ` is pseudo-effective. Suppose that for some integer `k ≥ 1`
with `kA` integral the function `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is unbounded. Then there
are a smooth projective variety `Y` of dimension `n`, a prime divisor `T`, an ample `ℚ`-divisor
`C₀` and an `ℝ`-divisor `B₀ ≥ 0` on `Y` such that `(Y, T + B₀)` is log smooth, `T` is not a
component of `B₀`, the coefficients of `B₀` are smaller than `1`, `K_Y + T + C₀ + B₀` is
pseudo-effective with `σ_T(K_Y + T + C₀ + B₀) = 0`, and non-vanishing for `K_Y + T + C₀ + B₀`
implies non-vanishing for `K_X + Δ`. Here non-vanishing for an `ℝ`-divisor `D` means that `D` is
`ℝ`-linearly equivalent to an effective `ℝ`-divisor. The pair `(Y, T + B₀)` is purely log terminal.

## Main results

* `exists_plt_reduction_of_not_bddAbove_h0`: if `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is unbounded,
  then non-vanishing for `K_X + Δ` follows from non-vanishing for `K_Y + T + C₀ + B₀`, where
  `(Y, T + B₀)` is log smooth and `σ_T(K_Y + T + C₀ + B₀) = 0`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`. The dimension of `X` (resp. `Y`) enters through a
canonical divisor `K` (resp. `K_Y`) of dimension `n` (`Mori.Divisor.IsCanonicalDivisor`);
smoothness is part of `IsLogSmooth`. Ample `ℚ`-divisors are `Mori.QDivisor`s whose underlying
`ℝ`-divisor is ample in the sense of `Flips.IsRelativelyAmple` over `Spec ℂ`. That `kA` is
integral is recorded by a divisor `L` with `L = kA` as `ℚ`-divisors, and unboundedness of `m ↦ h⁰`
on `ℕ` is the negation of `BddAbove` of its range. The prime divisor `T`, as an `ℝ`-divisor, is
`Finsupp.single T 1`, and `σ_T` is `Mori.DivisorOver.sigma` along
`Mori.DivisorOver.ofPrimeDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

open Set in
/-- If finitely many continuous functions of `t ∈ [0, u]` are `< 1` at `0`, all other functions
are `< 1` throughout, and some function is `≥ 1` at `u`, then there is a first time `s` at which
some function reaches `1`; all of them are `≤ 1` there. -/
private theorem exists_first_time {ι : Type*} (Ps : Finset ι) (g : ι → ℝ → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hg : ∀ i, ContinuousOn (g i) (Icc 0 u))
    (hP : ∀ t ∈ Icc 0 u, ∀ i ∉ Ps, g i t < 1)
    (h0 : ∀ i, g i 0 < 1) (hu : ∃ i, 1 ≤ g i u) :
    ∃ s ∈ Icc 0 u, (∀ i, g i s ≤ 1) ∧ ∃ i, 1 ≤ g i s := by
  classical
  let J : Set ℝ := ⋃ i ∈ Ps, (Icc 0 u ∩ g i ⁻¹' Ici 1)
  have hJc : IsClosed J := isClosed_biUnion_finset fun i _ =>
    (hg i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hJmem : ∀ t, t ∈ J ↔ t ∈ Icc 0 u ∧ ∃ i, 1 ≤ g i t := by
    intro t
    simp only [J, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici, exists_prop]
    constructor
    · rintro ⟨i, -, h1, h2⟩; exact ⟨h1, i, h2⟩
    · rintro ⟨h1, i, h2⟩
      by_cases hi : i ∈ Ps
      · exact ⟨i, hi, h1, h2⟩
      · exact absurd (hP t h1 i hi) (not_lt.2 h2)
  have hne : J.Nonempty := by
    obtain ⟨i, hi⟩ := hu
    exact ⟨u, (hJmem u).2 ⟨⟨hu0, le_rfl⟩, i, hi⟩⟩
  have hbdd : BddBelow J := ⟨0, fun t ht => ((hJmem t).1 ht).1.1⟩
  have hs : sInf J ∈ J := hJc.csInf_mem hne hbdd
  obtain ⟨hsI, i₀, hi₀⟩ := (hJmem _).1 hs
  have hs0 : sInf J ≠ 0 := by
    intro h
    rw [h] at hi₀
    exact absurd (h0 i₀) (not_lt.2 hi₀)
  have hspos : 0 < sInf J := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
  refine ⟨sInf J, hsI, fun i => ?_, i₀, hi₀⟩
  have hlt : ∀ t ∈ Ico 0 (sInf J), g i t ≤ 1 := by
    intro t ht
    have htI : t ∈ Icc 0 u := ⟨ht.1, ht.2.le.trans hsI.2⟩
    by_contra hcon
    have : t ∈ J := (hJmem t).2 ⟨htI, i, (not_le.1 hcon).le⟩
    exact absurd (csInf_le hbdd this) (not_le.2 ht.2)
  have hcl : IsClosed (Icc 0 (sInf J) ∩ g i ⁻¹' Iic 1) :=
    ((hg i).mono (Icc_subset_Icc_right hsI.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hsub : Ico 0 (sInf J) ⊆ Icc 0 (sInf J) ∩ g i ⁻¹' Iic 1 :=
    fun t ht => ⟨⟨ht.1, ht.2.le⟩, hlt t ht⟩
  have : sInf J ∈ closure (Ico 0 (sInf J)) := by
    rw [closure_Ico hspos.ne]
    exact ⟨hsI.1, le_rfl⟩
  exact (closure_minimal hsub hcl this).2

private theorem isSmoothVariety_of_isSmoothScheme' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [AlgebraicGeometry.IsVariety ℂ sX] (hsm : IsSmoothScheme sX) :
    IsSmoothVariety ℂ sX := by
  haveI : Smooth sX := MMP.Threefold.Resolution.smooth_of_isSmoothScheme hsm
  exact IsSmoothVariety.mk

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux' {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- A reduced divisor whose components are among those of an snc divisor is snc. -/
private theorem isSNCDivisor_of_support_subset_aux' {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {D D' : Divisor X} (hD : IsSNCDivisor sX D)
    (hD' : ∀ E, D'.coeff E = 0 ∨ D'.coeff E = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sX D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hjE⟩ := hD.2.2 p hp
  refine ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz, ?_, ?_⟩
  · intro E E' hEE'
    have h1 := congrArg Subtype.val (hj hEE')
    exact Subtype.ext h1
  · intro E
    exact hjE ⟨E.1, h E.2.1, E.2.2⟩

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq' {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold Intersection.reducedDivisor
  rw [Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

section Datum

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y]
  [CompactSpace Y] {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ}
  {L : Divisor X} {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]

/-- For `t ∈ [0, m]` the crepant boundary `Θ_t` has nonnegative coefficients along the
non-exceptional primes. -/
private theorem UnboundedDatum.Θ_nonneg_of_not_exceptional (hA : 0 ≤ A) (hB : 0 ≤ B)
    (D : UnboundedDatum sX n K A B k L π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.m)
    {Q : Mori.PrimeDivisor Y} (hQ : ¬ IsExceptionalPrimeDivisor sX π Q) : 0 ≤ D.Θ t Q := by
  classical
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hΘ := D.isCrepantBoundaryWith_Θ t ht
  have hn : topologicalKrullDim X = n := hΘ.1
  obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY
    D.isBirationalMorphism hQ
  have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1
    D.isBirationalMorphism hPeq
  have e1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
    D.isBirationalMorphism hΘ hinv
  have hA0 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA P
  have hB0 : 0 ≤ B P := hB P
  have hH0 : 0 ≤ D.H P := D.H_nonneg P
  have hcoef : ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B + (t / D.m) • D.H) P =
      ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P := rfl
  have e1' : (D.Θ t) Q = ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P :=
    e1.trans hcoef
  rw [e1']
  have h5 : 0 ≤ ((D.m : ℝ) - t) / D.m * (A P : ℝ) :=
    mul_nonneg (div_nonneg (by linarith [ht.2]) hmpos.le) hA0
  have h6 : 0 ≤ t / D.m * D.H P := mul_nonneg (div_nonneg ht.1 hmpos.le) hH0
  linarith

/-- Off `Σ_Y` the coefficient of `Γ_t` is the coefficient of `C`. -/
private theorem UnboundedDatum.coeff_Γ_eq_C (hA : 0 ≤ A) (hB : 0 ≤ B)
    (D : UnboundedDatum sX n K A B k L π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.m)
    (P : Mori.PrimeDivisor Y) (hS : D.S.coeff P ≠ 1) : (D.Γ t).coeff P = D.C P := by
  classical
  have hPS : P ∉ D.S.support := by
    intro h
    have h0 : D.S.coeff P ≠ 0 := Finsupp.mem_support_iff.1 h
    exact hS ((D.coeff_S P).resolve_left h0)
  have hCP : D.C P = ((D.c : ℝ))⁻¹ * ((D.C' P : ℤ) : ℝ) := by
    rw [D.C_eq]; rfl
  rcases D.coeff_C' P with h0 | h1
  · have hPC : P ∉ D.C'.support := by
      intro h
      exact (Finsupp.mem_support_iff.1 h) h0
    have hΓ : D.Γ t P = 0 := by
      by_contra h
      have := D.support_Γ_subset hA hB ht (Finsupp.mem_support_iff.2 h)
      rcases Finset.mem_union.1 this with h' | h'
      · exact hPC h'
      · exact hPS h'
    have hC0 : D.C P = 0 := by
      rw [hCP]
      have : D.C' P = 0 := h0
      rw [this]; simp
    exact hΓ.trans hC0.symm
  · have hC1 : D.C P = ((D.c : ℝ))⁻¹ := by
      rw [hCP]
      have : D.C' P = 1 := h1
      rw [this]; simp
    have hcpos : (0 : ℝ) < ((D.c : ℝ))⁻¹ := by
      have : (0 : ℝ) < D.c := by exact_mod_cast (by have := D.two_le_c; omega : 0 < D.c)
      positivity
    have hRP : D.R t P = 0 := by
      by_contra h
      exact hPS (D.support_R_subset_support_S hA hB ht (Finsupp.mem_support_iff.2 h))
    have hex : ¬ IsExceptionalPrimeDivisor sX π P := fun h =>
      hS ((D.coeff_S_eq_one_iff P).2 (Or.inr h))
    have hpAE : D.pullbackA'Exc P = 0 := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hex]
    have hΘ := D.Θ_nonneg_of_not_exceptional hA hB ht hex
    have hNσ : D.Nσ P = 0 := by
      have hσ0 : ¬ 0 < (DivisorOver.ofPrimeDivisor ℂ
          (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ (π ≫ sX)) P).sigma
            D.pullbackKΔ := fun h => by
        have := D.coeff_C'_eq_zero_of_sigma_pos P h
        rw [h1] at this
        exact one_ne_zero this
      have h2 := D.isSigmaNegativePart_Nσ.ofReal_coeff P
      have h3 : ENNReal.ofReal (D.Nσ.coeff P) = 0 := by
        rw [h2]; exact nonpos_iff_eq_zero.1 (not_lt.1 hσ0)
      have h4 := ENNReal.ofReal_eq_zero.1 h3
      exact le_antisymm h4 (D.isSigmaNegativePart_Nσ.nonneg P)
    have hN : D.N t P = 0 := by
      rw [D.N_eq]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, negPart_def,
        Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.neg_apply]
      rw [hpAE, hNσ, max_eq_right (by linarith : -(D.Θ t) P ≤ 0)]
      simp
    have hΦ : D.Φ t P = ((D.c : ℝ))⁻¹ := by
      rw [D.Φ_eq, Finsupp.add_apply, hRP, add_zero, hC1]
    rw [hC1]
    change (D.Γ t) P = _
    rw [D.Γ_eq, Finsupp.sub_apply, Finsupp.inf_apply, hΦ, hN]
    rw [inf_of_le_right hcpos.le]
    ring

/-- The first time at which a coefficient of `Γ_t` reaches `1` gives the data `T`, `C₀`, `B₀` of
the splitting `Γ_s = T + C₀ + B₀`. -/
private theorem UnboundedDatum.exists_split (hK : K.IsCanonicalDivisor sX n) (hA0 : 0 ≤ A)
    (hB : 0 ≤ B)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    (D : UnboundedDatum sX n K A B k L π) :
    ∃ (T : Mori.PrimeDivisor Y) (C₀ : QDivisor Y) (B₀ : RDivisor Y) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) ((D.m : ℝ) - D.ε) ∧
      IsRelativelyAmple (π ≫ sX) C₀.toRDivisor ∧ 0 ≤ B₀ ∧ B₀ T = 0 ∧ (∀ P, B₀ P < 1) ∧
      Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀ = D.Γ s ∧ 0 < (D.Γ s).coeff T ∧
      (∀ P, (Finsupp.single T (1 : ℝ) + B₀) P ≠ 0 → D.S.coeff P = 1) := by
  classical
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have hεlt : (D.ε : ℝ) < D.m := by exact_mod_cast D.ε_lt_m
  have hu0 : (0 : ℝ) ≤ (D.m : ℝ) - D.ε := by linarith
  have hsmY : IsSmoothScheme (π ≫ sX) := D.isLogResolution.2.2.1
  have hcartY : ∀ E : Divisor Y, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hsmY
  have hCC : ∀ G : RDivisor Y, IsCartierCombination G :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartY
  have hYn : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : IsProper (π ≫ sX) := D.isGrothendieckProjective_comp.isProper
  obtain ⟨s, hs, hle, P₀, hP₀⟩ := exists_first_time
    (D.C'.support ∪ D.S.support) (fun P t => (D.Γ t).coeff P) hu0
    (fun P => (D.continuousOn_coeff_Γ P).mono
      (Set.Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht P hP => by
      have htm : t ∈ Set.Icc (0 : ℝ) D.m := ⟨ht.1, by linarith [ht.2]⟩
      have : D.Γ t P = 0 := by
        by_contra h
        exact hP (D.support_Γ_subset hA0 hB htm (Finsupp.mem_support_iff.2 h))
      change D.Γ t P < 1
      rw [this]; exact one_pos)
    (fun P => D.coeff_Γ_zero_lt_one hA0 P)
    (D.exists_one_le_coeff_Γ hK hA0 hB hpsef)
  have hsm : s ∈ Set.Icc (0 : ℝ) D.m := ⟨hs.1, by linarith [hs.2]⟩
  set Γs := D.Γ s with hΓs
  have hle' : ∀ P, Γs P ≤ 1 := hle
  have hΓnn : ∀ P, 0 ≤ Γs P := by
    intro P
    rw [hΓs, D.Γ_eq, Finsupp.sub_apply, Finsupp.inf_apply]
    exact sub_nonneg.2 inf_le_left
  have hC0 : ∀ P, 0 ≤ D.C P := by
    intro P
    have hc : (0 : ℝ) ≤ ((D.c : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have : D.C P = ((D.c : ℝ))⁻¹ * ((D.C' P : ℤ) : ℝ) := by rw [D.C_eq]; rfl
    rw [this]
    refine mul_nonneg hc ?_
    rcases D.coeff_C' P with h | h
    · have : D.C' P = 0 := h
      rw [this]; simp
    · have : D.C' P = 1 := h
      rw [this]; simp
  have hClt : ∀ P, D.C P < 1 := by
    intro P
    have hcR : (2 : ℝ) ≤ D.c := by exact_mod_cast D.two_le_c
    have hc : ((D.c : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hcR
    have : D.C P = ((D.c : ℝ))⁻¹ * ((D.C' P : ℤ) : ℝ) := by rw [D.C_eq]; rfl
    rw [this]
    rcases D.coeff_C' P with h | h
    · have : D.C' P = 0 := h
      rw [this]; simp
    · have : D.C' P = 1 := h
      rw [this]; simp; linarith
  have hKey : ∀ P, D.C P ≤ Γs P ∧ (D.S.coeff P ≠ 1 → Γs P = D.C P) := by
    intro P
    by_cases hS : D.S.coeff P = 1
    · have h0 : D.C'.coeff P = 0 := D.coeff_C'_eq_zero_of_coeff_S P hS
      have : D.C P = 0 := by
        rw [D.C_eq]
        change ((D.c : ℝ))⁻¹ * ((D.C'.coeff P : ℤ) : ℝ) = 0
        rw [h0]; simp
      exact ⟨by rw [this]; exact hΓnn P, fun h => absurd hS h⟩
    · have := D.coeff_Γ_eq_C hA0 hB hsm P hS
      exact ⟨le_of_eq this.symm, fun _ => this⟩
  have hS1 : ∀ P, 1 ≤ Γs P → D.S.coeff P = 1 := by
    intro P hP
    by_contra h
    have := (hKey P).2 h
    have h2 := hClt P
    linarith
  have hone : ∀ P, Γs P = 1 → D.C P = 0 := by
    intro P hP
    have hS := hS1 P hP.ge
    have h0 : D.C'.coeff P = 0 := D.coeff_C'_eq_zero_of_coeff_S P hS
    rw [D.C_eq]
    change ((D.c : ℝ))⁻¹ * ((D.C'.coeff P : ℤ) : ℝ) = 0
    rw [h0]; simp
  have hT1 : Γs P₀ = 1 := le_antisymm (hle' P₀) hP₀
  set 𝒯' : Finset (Mori.PrimeDivisor Y) :=
    (Γs.support.filter fun P => Γs P = 1).erase P₀ with h𝒯'
  have hmem : ∀ P, P ∈ 𝒯' ↔ P ≠ P₀ ∧ Γs P = 1 := by
    intro P
    simp only [h𝒯', Finset.mem_erase, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h3]; exact one_ne_zero, h3⟩
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hUn : IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  obtain ⟨δ₀, hδ₀, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ (π ≫ sX)
    (𝟙 (Spec (CommRingCat.of ℂ))) hYn hUn (π ≫ sX) (Category.comp_id _)
    D.isRelativelyAmple_C (ι := ↥𝒯')
    (fun P => (Finsupp.single (P : Mori.PrimeDivisor Y) (1 : ℝ) : RDivisor Y))
    (fun P => hCC _)
  obtain ⟨δ, hδpos, hδlt⟩ := exists_rat_btwn (lt_min hδ₀ one_pos)
  have hδ0 : (0 : ℝ) < δ := hδpos
  have hδ1 : (δ : ℝ) < 1 := hδlt.trans_le (min_le_right _ _)
  have hδ₀' : (δ : ℝ) < δ₀ := hδlt.trans_le (min_le_left _ _)
  let E : RDivisor Y := ∑ P ∈ 𝒯', Finsupp.single P (1 : ℝ)
  have hE : ∀ P, E P = if P ∈ 𝒯' then 1 else 0 := by
    intro P
    simp [E, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hample : IsRelativelyAmple (π ≫ sX) (D.C + (δ : ℝ) • E) := by
    have := hamp (fun _ => (δ : ℝ)) (fun _ => by rw [abs_of_pos hδ0]; exact hδ₀')
    have e : (∑ i : ↥𝒯', (δ : ℝ) • (Finsupp.single (i : Mori.PrimeDivisor Y) (1 : ℝ) :
        RDivisor Y)) = (δ : ℝ) • E := by
      rw [← Finset.smul_sum]
      congr 1
      exact Finset.sum_coe_sort 𝒯' (fun P => (Finsupp.single P (1 : ℝ) : RDivisor Y))
    rw [e] at this
    exact this
  let C₀ : QDivisor Y := ((D.c : ℚ))⁻¹ • Divisor.toQDivisor D.C' +
    δ • ∑ P ∈ 𝒯', (Finsupp.single P (1 : ℚ) : QDivisor Y)
  have hC₀ : C₀.toRDivisor = D.C + (δ : ℝ) • E := by
    refine Finsupp.ext fun P => ?_
    have h1 : C₀.toRDivisor P = ((C₀ P : ℚ) : ℝ) := rfl
    have h2 : C₀ P = ((D.c : ℚ))⁻¹ * ((D.C' P : ℤ) : ℚ) +
        δ * (if P ∈ 𝒯' then 1 else 0) := by
      simp only [C₀, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.finset_sum_apply,
        Finsupp.single_apply]
      simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs]
    have h3 : D.C P = ((D.c : ℝ))⁻¹ * ((D.C' P : ℤ) : ℝ) := by rw [D.C_eq]; rfl
    rw [h1, h2, Finsupp.add_apply, Finsupp.smul_apply, hE, h3]
    push_cast
    split_ifs <;> simp
  let B₀ : RDivisor Y := Γs - D.C - Finsupp.single P₀ (1 : ℝ) - (δ : ℝ) • E
  have hB₀ : ∀ P, B₀ P = Γs P - D.C P - (if P = P₀ then 1 else 0) -
      δ * (if P ∈ 𝒯' then 1 else 0) := by
    intro P
    simp only [B₀, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hE,
      Finsupp.single_apply]
    simp [eq_comm]
  have hT𝒯' : P₀ ∉ 𝒯' := by
    rw [hmem]; exact fun h => h.1 rfl
  have hcases : ∀ P, (P = P₀ ∧ B₀ P = 0) ∨ (P ∈ 𝒯' ∧ B₀ P = 1 - δ) ∨
      (P ≠ P₀ ∧ P ∉ 𝒯' ∧ Γs P < 1 ∧ B₀ P = Γs P - D.C P) := by
    intro P
    by_cases h1 : P = P₀
    · subst h1
      left
      refine ⟨rfl, ?_⟩
      rw [hB₀, if_neg hT𝒯', if_pos rfl, hone _ hT1, hT1]; ring
    · by_cases h2 : P ∈ 𝒯'
      · right; left
        refine ⟨h2, ?_⟩
        have hP1 := ((hmem P).1 h2).2
        rw [hB₀, if_pos h2, if_neg h1, hone _ hP1, hP1]; ring
      · right; right
        refine ⟨h1, h2, ?_, ?_⟩
        · refine lt_of_le_of_ne (hle' P) fun h => h2 ((hmem P).2 ⟨h1, h⟩)
        · rw [hB₀, if_neg h2, if_neg h1]; ring
  have hsum : Finsupp.single P₀ (1 : ℝ) + C₀.toRDivisor + B₀ = Γs := by
    rw [hC₀]
    simp only [B₀]
    abel
  refine ⟨P₀, C₀, B₀, s, hs, ?_, ?_, ?_, ?_, hsum, ?_, ?_⟩
  · rw [hC₀]; exact hample
  · intro P
    change (0 : ℝ) ≤ B₀ P
    rcases hcases P with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, h⟩
    · exact h.ge
    · rw [h]; linarith
    · rw [h]; exact sub_nonneg.2 (hKey P).1
  · exact ((hcases P₀).resolve_right (fun h => h.elim (fun h => hT𝒯' h.1) fun h => h.1 rfl)).2
  · intro P
    rcases hcases P with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h1, h⟩
    · rw [h]; exact one_pos
    · rw [h]; linarith
    · rw [h]; linarith [hC0 P]
  · change 0 < Γs P₀
    rw [hT1]; exact one_pos
  · intro P hP
    rcases hcases P with ⟨rfl, -⟩ | ⟨h, h'⟩ | ⟨h1, -, -, h⟩
    · exact hS1 _ hT1.ge
    · exact hS1 _ (((hmem P).1 h).2).ge
    · by_contra hS
      apply hP
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h1), zero_add, h,
        (hKey P).2 hS]
      ring

end Datum

/-- **Reduction to a purely log terminal pair in the unbounded case**. Let `X` be a smooth
projective complex variety with canonical divisor `K` of dimension `n ≥ 1`, and `Δ = A + B` with
`A ≥ 0` an ample `ℚ`-divisor and `B ≥ 0`, such that `(X, Δ)` is log smooth, all coefficients of `Δ`
are smaller than `1` and `K + Δ` is pseudo-effective. If for some integer `k ≥ 1` and divisor
`L = kA` the function `m ↦ h⁰(X, 𝒪_X(⌊mk(K + Δ)⌋ + L))` is unbounded, then there are a smooth
projective variety `Y` with a canonical divisor `K_Y` of dimension `n`, a prime divisor `T`, an
ample `ℚ`-divisor `C₀` and an `ℝ`-divisor `B₀ ≥ 0` on `Y` such that `(Y, T + B₀)` is log smooth,
`T` is not a component of `B₀`, every coefficient of `B₀` is smaller than `1`, `K_Y + T + C₀ + B₀`
is pseudo-effective with `σ_T(K_Y + T + C₀ + B₀) = 0`, and if `K_Y + T + C₀ + B₀ ∼_ℝ G` for some
`G ≥ 0` then `K + Δ ∼_ℝ D` for some `D ≥ 0`. -/
@[mmp "lem_bnv_unbounded"]
public theorem exists_plt_reduction_of_not_bddAbove_h0 {n : ℕ} (hn : 1 ≤ n)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {A : QDivisor X} (hA0 : 0 ≤ A) (hA : IsRelativelyAmple sX (QDivisor.toRDivisor A))
    {B : RDivisor X} (hB : 0 ≤ B)
    (hΔ : IsLogSmooth sX (QDivisor.toRDivisor A + B))
    (hΔ1 : ∀ P, (QDivisor.toRDivisor A + B) P < 1)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    {k : ℕ} (hk : 1 ≤ k) {L : Divisor X} (hL : Divisor.toQDivisor L = (k : ℚ) • A)
    (hunbdd : ¬ BddAbove (Set.range fun m : ℕ =>
      Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown
        (((m : ℝ) * k) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))) + L))) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (sY : Y ⟶ Spec (.of ℂ)) (K_Y : Divisor Y) (T : Mori.PrimeDivisor Y)
      (C₀ : QDivisor Y) (B₀ : RDivisor Y),
      Mori.IsProjectiveVariety ℂ sY ∧ K_Y.IsCanonicalDivisor sY n ∧
      IsRelativelyAmple sY C₀.toRDivisor ∧ 0 ≤ B₀ ∧ B₀ T = 0 ∧ (∀ P, B₀ P < 1) ∧
      ∃ hlog : IsLogSmooth sY (Finsupp.single T (1 : ℝ) + B₀),
        RDivisor.IsPseudoEffectiveOver sY
          (Divisor.toRDivisor K_Y + (Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀)) ∧
        (DivisorOver.ofPrimeDivisor ℂ hlog.isLogPair.isNormalVariety T).sigma
          (Divisor.toRDivisor K_Y + (Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀)) = 0 ∧
        ∀ G : RDivisor Y, 0 ≤ G →
          RDivisor.RLinearlyEquivalent
            (Divisor.toRDivisor K_Y + (Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀)) G →
          ∃ D : RDivisor X, 0 ≤ D ∧
            (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).RLinearlyEquivalent D := by
  classical
  haveI hprojX : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hX
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI hsmX : IsSmoothVariety ℂ sX := isSmoothVariety_of_isSmoothScheme' hΔ.isSmoothScheme
  obtain ⟨Y, hLN, hNY, hCY, π, hYv, hdom, ⟨D⟩⟩ :=
    exists_unboundedDatum_of_not_bddAbove_h0 hn hX hK hA0 hA hB hΔ hΔ1 hpsef hk hL hunbdd
  haveI := hLN
  haveI := hNY
  haveI := hCY
  haveI := hYv
  haveI := hdom
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (π ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  obtain ⟨T, C₀, B₀, s, hs, hamp, hB0, hBT, hB1, hsum, hpos, hsupp⟩ :=
    D.exists_split hK hA0 hB hpsef
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYn : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  have hsmY : IsSmoothScheme (π ≫ sX) := D.isLogResolution.2.2.1
  have hcartY : ∀ E : Divisor Y, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hsmY
  have hCC : ∀ G : RDivisor Y, IsCartierCombination G :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartY
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hKY : D.KY.IsCanonicalDivisor (π ≫ sX) n := by
    have hσ0 : D.σ ≠ 0 := (D.isCrepantBoundaryWith_Θ 0 ⟨le_rfl, hmpos.le⟩).2.1
    have hω0 : D.σ.toPluriForms sX ≠ 0 := toPluriForms_ne_zero_aux' hσ0
    have h1 : (formDivisor sX D.σ).IsCanonicalDivisor sX n := by
      rw [D.formDivisor_σ]; exact hK
    have hK' : (divisorOfForm (D.σ.toPluriForms sX)).IsCanonicalDivisor sX n := h1
    obtain ⟨hKYc, -⟩ :=
      Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
        hXn hω0 hK' π hYn D.isBirationalMorphism
    rw [D.KY_eq]; exact hKYc
  have hΔ'0 : ∀ P, 0 ≤ DivisorWithCoeffs.coeff (Finsupp.single T (1 : ℝ) + B₀) P := fun P => by
    change 0 ≤ (Finsupp.single T (1 : ℝ) + B₀) P
    rw [Finsupp.add_apply]
    refine add_nonneg ?_ (hB0 P)
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have hlog : IsLogSmooth (π ≫ sX) (Finsupp.single T (1 : ℝ) + B₀) := by
    refine ⟨⟨hYn, hΔ'0, ⟨n, D.KY, hKY, hCC _⟩⟩, hsmY, ?_⟩
    refine isSNCDivisor_of_support_subset_aux' D.isSNCDivisor_S ?_ ?_
    · intro P
      rw [coeff_reducedDivisor_eq']
      split_ifs <;> simp
    · intro P hP
      have hP1 : (Finsupp.single T (1 : ℝ) + B₀) P ≠ 0 := by
        by_contra h0
        have := coeff_reducedDivisor_eq' (Finsupp.single T (1 : ℝ) + B₀) P
        rw [if_neg (by simpa using h0)] at this
        exact (Finsupp.mem_support_iff.mp hP) this
      rw [Finsupp.mem_support_iff]
      intro h0
      have h0' : D.S.coeff P = 0 := h0
      rw [hsupp P hP1] at h0'
      exact one_ne_zero h0'
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, π ≫ sX, D.KY, T, C₀, B₀,
    (isProjectiveVariety_iff_isProjective ℂ _).2 D.isGrothendieckProjective_comp, hKY, hamp,
    hB0, hBT, hB1, hlog, ?_, ?_, ?_⟩
  · rw [hsum]
    exact (D.isSigmaNegativePart_add_Γ hA0 hB hΔ hpsef hs).isPseudoEffectiveOver
  · rw [hsum]
    exact D.sigma_add_Γ_eq_zero_of_coeff_pos hA0 hB hΔ hpsef hs T hpos
  · intro G hG0 hG
    rw [hsum] at hG
    exact D.exists_nonneg_rLinearlyEquivalent_of_KY_add_Γ hA0 hB hs hG0 hG

end MMP.BCHM
