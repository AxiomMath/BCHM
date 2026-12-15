module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.BigSmul
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BigFinite
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RationalHomogeneous
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RealRepresentativeBound
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Real homogeneity of the asymptotic order on big divisors

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X`, `D` a big `ℝ`-divisor on
`X` and `t > 0` a real number. Then the asymptotic order is positively homogeneous of degree one:
`o_E(t D) = t · o_E(D)`.

Since `|D|_ℚ` is built from `ℚ`-linear equivalence, scaling by an irrational `t` does not map
`|D|_ℚ` onto `|t D|_ℚ`, so the case of rational `t`,
`Mori.DivisorOver.asymptoticOrder_ratCast_smul`, does not extend formally. By
`Mori.RDivisor.IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg` there is an effective
`D₀ ∼_ℚ D`, which bounds `o_E(u D) ≤ u · ord_E(D₀)` for every real `u > 0`; combining this with
`Mori.DivisorOver.asymptoticOrder_add_le` and the rational case, and approximating `t` by rationals
from both sides, gives the equality.

## Main results

* `Mori.DivisorOver.asymptoticOrder_smul_of_isBigOver`: `o_E(t • D) = t · o_E(D)` for a big
  `ℝ`-divisor `D` and a real `t > 0`.

## Implementation notes

The asymptotic order takes values in `ℝ≥0∞`, so the factor `t` enters as `ENNReal.ofReal t`.
Bigness is `Mori.RDivisor.IsBigOver` for the structure morphism `sX : X ⟶ Spec ℂ`, whose
projectivity is part of that predicate; the hypotheses on `X` are those under which
`Mori.RDivisor.IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg` applies.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

namespace MMP.Mori.DivisorOver

/-- Every `ℝ`-divisor on a smooth variety is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_all {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] (D : RDivisor X) :
    MMP.Flips.IsCartierCombination D :=
  Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier
    ((Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1) D

/-- For a big divisor, there is a constant `c` with `o_E(u • D) ≤ u * c` for all real `u > 0`. -/
private theorem exists_asymptoticOrder_smul_le {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) :
    ∃ c : ℝ, ∀ u : ℝ, 0 < u →
      E.asymptoticOrder (u • D) ≤ ENNReal.ofReal u * ENNReal.ofReal c := by
  obtain ⟨m, hm, H, hH0, -, E', hE', k, q, φ, hq⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hH : (0 : RDivisor X) ≤ Divisor.toRDivisor H := by
    intro p
    have h1 : (0 : ℤ) ≤ H.coeff p := hH0 p
    have h2 := Divisor.coeff_toRDivisor H p
    change (0 : ℝ) ≤ (Divisor.toRDivisor H).coeff p
    rw [h2]
    exact_mod_cast h1
  have hm' : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  set D₀ : RDivisor X := (m : ℝ)⁻¹ • Divisor.toRDivisor H + E' with hD₀
  have hD₀nn : 0 ≤ D₀ := add_nonneg (smul_nonneg hm' hH) hE'
  refine ⟨E.ord D₀, fun u hu => ?_⟩
  have hrep := asymptoticOrder_le_ord_of_rLinearlyEquivalent E (hD.smul hu)
    (smul_nonneg hu.le hD₀nn) (D' := u • D₀)
    ⟨k, fun i => -(u * (q i : ℝ)), φ, by
      rw [← smul_sub, ← neg_sub, hq, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_smul]⟩
  have hord : E.ord (u • D₀) = u * E.ord D₀ := by
    have := ord_smul_add_smul E (isCartierCombination_all (sX := sX) D₀)
      (isCartierCombination_all (sX := sX) D₀) u 0
    simpa using this
  rw [hord, ENNReal.ofReal_mul hu.le] at hrep
  exact hrep

/-- **Real homogeneity of the asymptotic order.** Let `X` be a smooth projective variety over `ℂ`
with structure morphism `sX`, `E` a divisor over `X`, `D` a big `ℝ`-divisor on `X` and `t > 0`
real. Then `o_E(t • D) = t · o_E(D)`. -/
@[mmp "lem_nak_order_real_homogeneous"]
public theorem asymptoticOrder_smul_of_isBigOver {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) {t : ℝ} (ht : 0 < t) :
    E.asymptoticOrder (t • D) = ENNReal.ofReal t * E.asymptoticOrder D := by
  obtain ⟨c, hc⟩ := exists_asymptoticOrder_smul_le E hD
  set A := E.asymptoticOrder D with hA
  set T := E.asymptoticOrder (t • D) with hT
  set C := ENNReal.ofReal c with hC
  have hAt : A ≠ ⊤ := (asymptoticOrder_lt_top_of_isBigOver E hD).ne
  have hTt : T ≠ ⊤ := (asymptoticOrder_lt_top_of_isBigOver E (hD.smul ht)).ne
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  set α := A.toReal with hα
  set τ := T.toReal with hτ
  have hCr : C.toReal = max c 0 := by rw [hC, ENNReal.toReal_ofReal']
  have hmax : 0 ≤ max c 0 := le_max_right _ _
  have key1 : ∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < t →
      τ ≤ s * α + (t - s) * max c 0 := by
    intro s hs0 hst
    have hsq : (0 : ℚ) < s := by exact_mod_cast hs0
    have hts : 0 < t - (s : ℝ) := sub_pos.2 hst
    have hsum : t • D = (s : ℝ) • D + (t - s) • D := by module
    have h1 : T ≤ ENNReal.ofReal s * A + ENNReal.ofReal (t - s) * C := by
      calc T = E.asymptoticOrder ((s : ℝ) • D + (t - s) • D) := by rw [hT, hsum]
        _ ≤ E.asymptoticOrder ((s : ℝ) • D) + E.asymptoticOrder ((t - s) • D) :=
          asymptoticOrder_add_le E (isCartierCombination_all (sX := sX) _)
            (isCartierCombination_all (sX := sX) _)
        _ ≤ _ := by
          rw [asymptoticOrder_ratCast_smul E D hsq]
          exact add_le_add le_rfl (hc _ hts)
    have h2 := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt⟩) h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal hts.le, hCr] at h2
    exact h2
  have key2 : ∀ s : ℚ, t < (s : ℝ) →
      (s : ℝ) * α ≤ τ + (s - t) * max c 0 := by
    intro s hst
    have hs0 : 0 < (s : ℝ) := ht.trans hst
    have hsq : (0 : ℚ) < s := by exact_mod_cast hs0
    have hts : 0 < (s : ℝ) - t := sub_pos.2 hst
    have hsum : (s : ℝ) • D = t • D + ((s : ℝ) - t) • D := by module
    have h1 : ENNReal.ofReal s * A ≤ T + ENNReal.ofReal ((s : ℝ) - t) * C := by
      calc ENNReal.ofReal s * A = E.asymptoticOrder ((s : ℝ) • D) :=
            (asymptoticOrder_ratCast_smul E D hsq).symm
        _ = E.asymptoticOrder (t • D + ((s : ℝ) - t) • D) := by rw [hsum]
        _ ≤ E.asymptoticOrder (t • D) + E.asymptoticOrder (((s : ℝ) - t) • D) :=
          asymptoticOrder_add_le E (isCartierCombination_all (sX := sX) _)
            (isCartierCombination_all (sX := sX) _)
        _ ≤ _ := add_le_add le_rfl (hc _ hts)
    have h2 := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.2 ⟨hTt,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt⟩) h1
    rw [ENNReal.toReal_add hTt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal hts.le, hCr] at h2
    exact h2
  have hK : 0 < max c 0 + |α| + 1 := by positivity
  have hle : τ ≤ t * α := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (max_lt (sub_lt_self t (div_pos hε hK)) ht)
    have hs3 := (le_max_left _ _).trans_lt hs1
    have hs0 : 0 < (s : ℝ) := (le_max_right _ _).trans_lt hs1
    have h := key1 s hs0 hs2
    have h4 : t - ε / (max c 0 + |α| + 1) < s := hs3
    rw [sub_lt_comm, lt_div_iff₀ hK] at h4
    have h5 : (t - s) * α ≥ -((t - s) * |α|) := by
      have := neg_abs_le α
      nlinarith [sub_pos.2 hs2]
    nlinarith [sub_pos.2 hs2, abs_nonneg α, hmax]
  have hge : t * α ≤ τ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (lt_add_of_pos_right t (div_pos hε hK))
    have h := key2 s hs1
    have h4 : (s : ℝ) < t + ε / (max c 0 + |α| + 1) := hs2
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hK] at h4
    nlinarith [sub_pos.2 hs1, abs_nonneg α, hmax, neg_abs_le α, le_abs_self α]
  have hEq : τ = t * α := le_antisymm hle hge
  have hRHS : ENNReal.ofReal t * A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt
  refine (ENNReal.toReal_eq_toReal_iff' hTt hRHS).1 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
  exact hEq

end MMP.Mori.DivisorOver
