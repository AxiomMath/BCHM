module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AmpleNumericallyTrivialTwist
public import MMP.AlgebraicGeometry.Positivity.Big.BigNumerical
public import MMP.AlgebraicGeometry.Positivity.Big.BigOpen
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BigFinite
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RationalHomogeneous
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# The asymptotic order of a big divisor is a numerical invariant

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X` and `D, D'` two
`ℝ`-divisors on `X` with `D` big and `D'` numerically equivalent to `D`. Then the asymptotic orders
of `D'` and `D` along `E` coincide: `o_E(D') = o_E(D)`.

## Main results

* `Mori.DivisorOver.asymptoticOrder_eq_of_isWeilNumericallyEquivalentOver`: numerically equivalent
  `ℝ`-divisors, one of them big, have the same asymptotic order along every divisor over `X`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism
`sX : X ⟶ Spec ℂ`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from smoothness and are assumed
because the divisor predicates are stated under them. Bigness is `Mori.RDivisor.IsBigOver` along
`sX`, which contains the projectivity of `sX`. Numerical equivalence `D' ≡ D` is
`Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along `sX`. The divisor `E` over `X` is a
`Mori.DivisorOver`, and the asymptotic order is `Mori.DivisorOver.asymptoticOrder`, with values in
`[0, +∞]`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

section Aux

open MMP.Flips

/-- A real multiple of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_smul' {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (hD : IsCartierCombination D) (c : ℝ) :
    IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  refine ⟨m, c • r, L, hL, ?_⟩
  rw [Finset.smul_sum]
  simp only [Pi.smul_apply, smul_smul, smul_eq_mul]

/-- Every intersection number of the zero divisor vanishes. -/
private theorem eq_zero_of_isRIntersectionNumber_zero' {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (C : ProperCurve sX) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber k sX 0 r L C x) : x = 0 := by
  have h0 := MMP.Flips.isRIntersectionNumber_sum_degreeOn k sX C (fun _ : Fin 0 => (0 : ℝ))
    (fun _ => 0) (fun i => i.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact (IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx h0

/-- A real multiple of a numerically trivial divisor is numerically trivial. -/
private theorem isNumericallyTrivialOver_smul' {k : Type} [Field k] {X W : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {f : X ⟶ W} {N : RDivisor X}
    (hN : MMP.Flips.IsNumericallyTrivialOver k sX f N) (t : ℝ) :
    MMP.Flips.IsNumericallyTrivialOver k sX f (t • N) := by
  refine ⟨isCartierCombination_smul' hN.1 t, hN.2.1,
    fun Γ hΓ _ _ _ x₁ _ _ _ x₂ hx₁ hx₂ => ?_⟩
  obtain ⟨_, _, _, y, hy⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) hN.1 Γ
  obtain ⟨_, _, _, z, hz⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) hN.2.1 Γ
  have hy0 : y = z := hN.2.2 Γ hΓ _ _ _ _ _ _ _ _ hy hz
  have hz0 := eq_zero_of_isRIntersectionNumber_zero' Γ hz
  have hsm := (IsRIntersectionNumber.eq_and_linear k sX Γ).2 _ _ _ _ _ _ _ _ t 0 hy hz
  simp only [zero_smul, add_zero] at hsm
  rw [(IsRIntersectionNumber.eq_and_linear k sX Γ).1 _ _ _ _ _ _ _ hx₁ hsm,
    eq_zero_of_isRIntersectionNumber_zero' Γ hx₂, hy0, hz0]
  ring

/-- Numerical equivalence of `ℝ`-divisors is symmetric. -/
private theorem isWeilNumericallyEquivalentOver_symm {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {D D' : RDivisor X}
    (h : MMP.Flips.IsWeilNumericallyEquivalentOver k sX sX D' D) :
    MMP.Flips.IsWeilNumericallyEquivalentOver k sX sX D D' := by
  have := isNumericallyTrivialOver_smul' h (-1)
  rw [neg_one_smul, neg_sub] at this
  exact this

end Aux

/-- One half of the numerical invariance: `o_E(D') ≤ o_E(D)` for `D` big and `D' ≡ D`. -/
private theorem asymptoticOrder_le_of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D D' : RDivisor X} (hD : D.IsBigOver sX)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    E.asymptoticOrder D' ≤ E.asymptoticOrder D := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  have hproj : IsGrothendieckProjective sX := hD.1
  obtain ⟨N, ι, H, -, -, hH, -⟩ :=
    Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hproj
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC := Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart
  obtain ⟨δ, hδ, hbig⟩ := hD.exists_pos_isBigOver_add_sum_smul (ι := Unit)
    (fun _ => -(Divisor.toRDivisor H))
  obtain ⟨t₀, ht₀0, ht₀δ⟩ := exists_rat_btwn hδ
  have hD₀ : (D - (t₀ : ℝ) • Divisor.toRDivisor H).IsBigOver sX := by
    have := hbig (fun _ => (t₀ : ℝ)) (fun _ => by rw [abs_of_pos ht₀0]; exact ht₀δ)
    convert this using 1
    simp [sub_eq_add_neg]
  have hamp : ∀ c : ℚ, 0 < c → Flips.IsRelativelyAmple sX ((c : ℝ) • Divisor.toRDivisor H) :=
    fun c hc => ⟨1, fun _ => (c : ℝ), fun _ => H, le_rfl, fun _ => (by exact_mod_cast hc : (0 : ℝ) < (c : ℝ)),
      fun _ => hH, by simp⟩
  have hP : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX (D' - D) 0 := by
    simpa only [Flips.IsWeilNumericallyEquivalentOver, sub_zero] using h
  have step : ∀ l : ℚ, 0 < l → l < 1 →
      E.asymptoticOrder D' ≤ ENNReal.ofReal (((1 - l : ℚ) : ℝ)) * E.asymptoticOrder D +
        ENNReal.ofReal (l : ℝ) * E.asymptoticOrder (D - (t₀ : ℝ) • Divisor.toRDivisor H) := by
    intro l hl0 hl1
    have hc : (0 : ℚ) < l * t₀ := mul_pos hl0 (by exact_mod_cast ht₀0)
    have hA' := Flips.IsRelativelyAmple.add_of_isWeilNumericallyEquivalentOver_zero hproj
      (hamp _ hc) hP
    have h0 := asymptoticOrder_eq_zero_of_isRelativelyAmple hproj E hA'
    have hsum : D' = (D - ((l * t₀ : ℚ) : ℝ) • Divisor.toRDivisor H) +
        (((l * t₀ : ℚ) : ℝ) • Divisor.toRDivisor H + (D' - D)) := by abel
    have h1 := (congrArg E.asymptoticOrder hsum).le.trans
      (asymptoticOrder_add_le E (hCC _) (hCC _))
    rw [h0, add_zero] at h1
    have hconv : D - ((l * t₀ : ℚ) : ℝ) • Divisor.toRDivisor H =
        ((1 - l : ℚ) : ℝ) • D + (l : ℝ) • (D - (t₀ : ℝ) • Divisor.toRDivisor H) := by
      push_cast
      module
    rw [hconv] at h1
    refine h1.trans ((asymptoticOrder_add_le E (hCC _) (hCC _)).trans_eq ?_)
    rw [asymptoticOrder_ratCast_smul E D (sub_pos.2 hl1),
      asymptoticOrder_ratCast_smul E _ hl0]
  have ha := asymptoticOrder_lt_top_of_isBigOver E hD
  have hb := asymptoticOrder_lt_top_of_isBigOver E hD₀
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hb' := ENNReal.ofReal_toReal hb.ne
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hpos : (0 : ℝ) < min 1 ((ε : ℝ) / ((E.asymptoticOrder
      (D - (t₀ : ℝ) • Divisor.toRDivisor H)).toReal + 1)) :=
    lt_min one_pos (div_pos hεR (by positivity))
  obtain ⟨l, hl0, hl1⟩ := exists_rat_btwn hpos
  have hl0' : (0 : ℚ) < l := by exact_mod_cast hl0
  have hl1' : l < 1 := by
    have := lt_of_lt_of_le hl1 (min_le_left _ _)
    exact_mod_cast this
  have hlε : (l : ℝ) * (E.asymptoticOrder
      (D - (t₀ : ℝ) • Divisor.toRDivisor H)).toReal ≤ ε := by
    have h2 := lt_of_lt_of_le hl1 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have := ENNReal.toReal_nonneg (a := E.asymptoticOrder (D - (t₀ : ℝ) • Divisor.toRDivisor H))
    nlinarith
  refine (step l hl0' hl1').trans ?_
  have e1 : ENNReal.ofReal (((1 - l : ℚ) : ℝ)) * E.asymptoticOrder D ≤ E.asymptoticOrder D := by
    refine (mul_le_mul' (ENNReal.ofReal_le_one.2 ?_) le_rfl).trans_eq (one_mul _)
    push_cast
    linarith
  have e2 : ENNReal.ofReal (l : ℝ) * E.asymptoticOrder (D - (t₀ : ℝ) • Divisor.toRDivisor H) ≤
      (ε : ENNReal) := by
    rw [← hb', ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hlε
  exact add_le_add e1 e2

/-- **The asymptotic order is a numerical invariant of big divisors.** Let `X` be a smooth
projective variety over `ℂ` with structure morphism `sX`, `E` a divisor over `X`, `D` a big
`ℝ`-divisor on `X` and `D'` an `ℝ`-divisor numerically equivalent to `D`. Then
`o_E(D') = o_E(D)`. -/
@[mmp "lem_nak_order_numerical"]
public theorem asymptoticOrder_eq_of_isWeilNumericallyEquivalentOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D D' : RDivisor X} (hD : D.IsBigOver sX)
    (h : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D' D) :
    E.asymptoticOrder D' = E.asymptoticOrder D := by
  exact le_antisymm (asymptoticOrder_le_of_isWeilNumericallyEquivalentOver E hD h)
    (asymptoticOrder_le_of_isWeilNumericallyEquivalentOver E
      (RDivisor.IsBigOver.of_isWeilNumericallyEquivalentOver hD h)
      (isWeilNumericallyEquivalentOver_symm h))

end MMP.Mori.DivisorOver
