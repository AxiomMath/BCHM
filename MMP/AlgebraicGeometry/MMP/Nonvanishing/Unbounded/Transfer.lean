module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.PhiAdjoint
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.REffective
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.DescentFromModel
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Non-vanishing on the resolution gives non-vanishing on `X`

Let `D : BCHM.UnboundedDatum` be an unbounded datum for `(X, Δ, k)` with `Δ = A + B`, where
`A ≥ 0` and `B ≥ 0`, along a log resolution `π : Y ⟶ X`, with parameters `m`, `ε` and boundaries
`Γ_t` on `Y`, and let `t ∈ [0, m - ε]`. If `K_Y + Γ_t ∼_ℝ G` for an effective `ℝ`-divisor `G` on
`Y`, then `K_X + Δ` is `ℝ`-linearly equivalent to an effective `ℝ`-divisor on `X`.

## Main results

* `BCHM.UnboundedDatum.exists_nonneg_rLinearlyEquivalent_of_KY_add_Γ`: if `K_Y + Γ_t ∼_ℝ G ≥ 0`
  for some `t ∈ [0, m - ε]`, then `K_X + Δ ∼_ℝ D'` for some `D' ≥ 0`.

## Implementation notes

Of the hypotheses on `(X, Δ, k)` only `A ≥ 0` and `B ≥ 0` are assumed: they make the divisors `Φ_t`
and `N_t` of the datum, hence `Φ_t ⊓ N_t`, effective for `t ∈ [0, m - ε]`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

private theorem rLinearlyEquivalent_smul_aux {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] {a b : RDivisor Z} (h : a.RLinearlyEquivalent b) (c : ℝ) :
    (c • a).RLinearlyEquivalent (c • b) := by
  obtain ⟨k, r, φ, h⟩ := h
  refine ⟨k, fun i => c * r i, φ, ?_⟩
  rw [← smul_sub, h, Finset.smul_sum]
  simp [mul_smul]

private theorem rLinearlyEquivalent_add_right_aux {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] {a b : RDivisor Z} (h : a.RLinearlyEquivalent b)
    (c : RDivisor Z) : (a + c).RLinearlyEquivalent (b + c) := by
  obtain ⟨k, r, φ, h⟩ := h
  exact ⟨k, r, φ, by rw [← h]; abel⟩

private theorem transformDivisor_eq_zero_aux (hX : IsNormalVariety 𝕜 sX) {π : Y ⟶ X}
    (hY : IsNormalVariety 𝕜 (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    {E : RDivisor Y} (hE : ∀ Q, ¬ IsExceptionalPrimeDivisor sX π Q → E Q = 0) :
    RationalMap.transformDivisor (X := Y) π.toRationalMap E = 0 := by
  refine Finsupp.ext fun P => ?_
  obtain ⟨Q, hQ, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hY hπ P
  rw [htr]
  refine hE Q ?_
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY hπ Q,
    hQ, P.coheight_genericPoint]
  norm_num

/-- For an unbounded datum with `A ≥ 0` and `B ≥ 0` and `t ∈ [0, m - ε]`, if
`K_Y + Γ_t ∼_ℝ G` for an effective `ℝ`-divisor `G` on `Y`, then `K_X + Δ ∼_ℝ D'` for an
effective `ℝ`-divisor `D'` on `X`. -/
@[mmp "lem_bnv_unbounded_transfer"]
public theorem UnboundedDatum.exists_nonneg_rLinearlyEquivalent_of_KY_add_Γ {n : ℕ}
    {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ((D.m : ℝ) - D.ε)) {G : RDivisor Y} (hG0 : 0 ≤ G)
    (hG : (Divisor.toRDivisor D.KY + D.Γ t).RLinearlyEquivalent G) :
    ∃ D' : RDivisor X, 0 ≤ D' ∧
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).RLinearlyEquivalent D' := by
  classical
  have hX : IsNormalVariety 𝕜 sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety 𝕜 (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have htm : t ∈ Set.Icc (0 : ℝ) (D.m : ℝ) := ⟨ht.1, by linarith [ht.2]⟩
  have hΘ := D.isCrepantBoundaryWith_Θ t htm
  have hn : topologicalKrullDim X = n := hΘ.1
  have hC0 : 0 ≤ D.C := by
    rw [D.C_eq, Finsupp.le_def]
    intro P
    have h1 : (0 : ℝ) ≤ ((D.C'.coeff P : ℤ) : ℝ) := by
      rcases D.coeff_C' P with h | h <;> rw [h] <;> norm_num
    show 0 ≤ (D.c : ℝ)⁻¹ * ((D.C' P : ℤ) : ℝ)
    exact mul_nonneg (by positivity) h1
  have hΦ0 : 0 ≤ D.Φ t := by
    rw [D.Φ_eq]
    exact add_nonneg hC0 (D.R_nonneg hA hB ht)
  have hAp0 : 0 ≤ D.pullbackA' := by
    have hL0 : 0 ≤ ((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A := by
      rw [Finsupp.le_def]
      intro P
      have hA0 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA P
      show 0 ≤ (D.ε : ℝ) / D.m * (A P : ℝ)
      exact mul_nonneg (div_nonneg hεpos.le hmpos.le) hA0
    exact (MMP.Fourfold.isEffective_of_isRCartierPullback π
      D.isRCartierPullback_pullbackA'.isRCartier hL0).2 _ D.isRCartierPullback_pullbackA'
  have hAexc0 : 0 ≤ D.pullbackA'Exc := by
    rw [D.pullbackA'Exc_eq, Finsupp.le_def]
    intro P
    by_cases hP : IsExceptionalPrimeDivisor sX π P
    · rw [Finsupp.filter_apply_pos _ _ hP]
      exact Finsupp.le_def.1 hAp0 P
    · rw [Finsupp.filter_apply_neg _ _ hP]
      exact le_rfl
  have hN0 : 0 ≤ D.N t := by
    rw [D.N_eq]
    exact add_nonneg (add_nonneg (smul_nonneg (by linarith [ht.1])
      D.isSigmaNegativePart_Nσ.nonneg) (negPart_nonneg _)) hAexc0
  have hmeet0 : 0 ≤ D.Φ t ⊓ D.N t := le_inf hΦ0 hN0
  have hΘnn : ∀ Q, ¬ IsExceptionalPrimeDivisor sX π Q → 0 ≤ D.Θ t Q := by
    intro Q hQ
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
  have hfG : RationalMap.transformDivisor (X := Y) π.toRationalMap
      ((D.Θ t)⁻ + D.pullbackA'Exc) = 0 := by
    refine transformDivisor_eq_zero_aux hX hY D.isBirationalMorphism fun Q hQ => ?_
    have h1 : D.pullbackA'Exc Q = 0 := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hQ]
    have h2 : (D.Θ t)⁻ Q = 0 := by
      have := hΘnn Q hQ
      simp [negPart_def, Finsupp.sup_apply, this]
    rw [Finsupp.add_apply, h1, h2, add_zero]
  have h0 : Divisor.toRDivisor (0 : Divisor Y) = 0 := by
    ext P; simp [Divisor.toRDivisor]
  have h0X : Divisor.toRDivisor (0 : Divisor X) = 0 := by
    ext P; simp [Divisor.toRDivisor]
  have hpb : IsRCartierPullback π (Divisor.toRDivisor (0 : Divisor X) +
      (t + 1) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))) ((t + 1) • D.pullbackKΔ) := by
    rw [h0X, zero_add]
    exact MMP.Fourfold.isRCartierPullback_smul _ D.isRCartierPullback_pullbackKΔ
  have h₁ : (Divisor.toRDivisor (0 : Divisor Y) + (Divisor.toRDivisor D.KY + D.Φ t)).RLinearlyEquivalent
      ((t + 1) • D.pullbackKΔ + ((D.Θ t)⁻ + D.pullbackA'Exc)) := by
    rw [h0, zero_add, ← add_assoc]
    exact D.rLinearlyEquivalent_KY_add_Φ htm
  have hsplit : Divisor.toRDivisor D.KY + D.Φ t =
      (Divisor.toRDivisor D.KY + D.Γ t) + D.Φ t ⊓ D.N t := by
    rw [D.Γ_eq]; abel
  have h₂ : (Divisor.toRDivisor (0 : Divisor Y) + (Divisor.toRDivisor D.KY + D.Φ t)).RLinearlyEquivalent
      (G + D.Φ t ⊓ D.N t) := by
    rw [h0, zero_add, hsplit]
    exact rLinearlyEquivalent_add_right_aux hG _
  obtain ⟨hlin, hnn⟩ := MMP.BCHM.rLinearlyEquivalent_transformDivisor_and_nonneg hX hY
    D.isBirationalMorphism (K_X := 0) (K_Y := 0) hpb hfG (add_nonneg hG0 hmeet0) h₁ h₂
  have hpos : (0 : ℝ) < t + 1 := by linarith [ht.1]
  refine ⟨((t + 1)⁻¹ : ℝ) • RationalMap.transformDivisor (X := Y) π.toRationalMap
    (G + D.Φ t ⊓ D.N t), smul_nonneg (by positivity) hnn, ?_⟩
  have := rLinearlyEquivalent_smul_aux hlin ((t + 1)⁻¹)
  rw [h0X, zero_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
  exact this

end MMP.BCHM
