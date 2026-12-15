module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreeLinearEquivalence
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreePrimePositive

/-!
# A pseudo-effective divisor has non-negative degree

Let `X` be a smooth projective variety of dimension `n` over `ℂ` and `H` an ample Cartier
divisor on `X` (for instance a hyperplane class `𝒪_X(H) ≅ ι^* 𝒪(1)` of a closed immersion
`ι : X ⟶ ℙᴺ_ℂ`). If `P` is a pseudo-effective `ℝ`-divisor on `X`, then
`deg_H(P) = (P · H^{n-1}) ≥ 0`.

For `ε > 0` the divisor `P + ε H` is big, so by Kodaira's lemma it is `ℚ`-linearly equivalent to
an effective `ℝ`-divisor `(1/m) H' + E`. The degree is invariant under `ℝ`-linear equivalence,
linear, and positive on prime divisors, so `deg_H(P) + ε deg_H(H) ≥ 0`; letting `ε → 0` gives
`deg_H(P) ≥ 0`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.hyperplaneDegree_nonneg`: `0 ≤ deg_H(P)` for a
  pseudo-effective `ℝ`-divisor `P`.

## Implementation notes

In [BCHM], `H` is a hyperplane class of a closed immersion `ι : X ⟶ ℙᴺ`. Such an `H` is ample
(`Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne`), and the inequality
holds for every ample Cartier divisor `H`, so the statement assumes only that `H` is ample over
`Spec ℂ` (`Flips.IsRelativelyAmpleCartier`). Pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along the structure morphism `sX`; it contains the
projectivity of `sX`. Properness of `sX`, which follows from projectivity, is assumed as an
instance because `Mori.RDivisor.hyperplaneDegree` is defined under it, as are the instances
`IsLocallyNoetherian X`, `IsNormal X` and `CompactSpace X`, which follow from smoothness. The
dimension of `X` is exactly `n`, and `hyperplaneDegree` is applied to the bound `hn.le`. The
statement in [BCHM] assumes `n ≥ 1`; for `n = 0` the variety has no prime divisors and the degree
vanishes, so this hypothesis is dropped.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **A pseudo-effective divisor has non-negative degree.** Let `X` be a smooth projective
variety of dimension `n` over `ℂ` and `H` an ample Cartier divisor on `X`. For every
pseudo-effective `ℝ`-divisor `P` on `X`, `deg_H(P) = (P · H^{n-1}) ≥ 0`. -/
@[mmp "lem_nud_pseff_degree_nonneg"]
public theorem IsPseudoEffectiveOver.hyperplaneDegree_nonneg {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (n : ℕ) (hn : topologicalKrullDim X = n) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) {P : RDivisor X}
    (hP : P.IsPseudoEffectiveOver sX) :
    0 ≤ hyperplaneDegree sX n hn.le H P := by
  classical
  have hnn : ∀ D : RDivisor X, 0 ≤ D → 0 ≤ hyperplaneDegree sX n hn.le H D := by
    intro D hD
    have hD' : D = D.sum fun P a => a • (Finsupp.single P (1 : ℝ) : RDivisor X) := by
      conv_lhs => rw [← Finsupp.sum_single D]
      refine Finsupp.sum_congr fun P _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hD', Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun Γ _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hD Γ) (hyperplaneDegree_single_pos sX n hn hH Γ).le
  have hA : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have key : ∀ ε : ℝ, 0 < ε → 0 ≤ hyperplaneDegree sX n hn.le H P +
      ε * hyperplaneDegree sX n hn.le H (Divisor.toRDivisor H) := by
    intro ε hε
    obtain ⟨m, hm, H', hH'0, -, E, hE, k, q, φ, hq⟩ :=
      (hP.2 _ hA ε hε).exists_qLinearlyEquivalent_inv_smul_add_nonneg
    have hR : (P + ε • Divisor.toRDivisor H).RLinearlyEquivalent
        ((m : ℝ)⁻¹ • Divisor.toRDivisor H' + E) := ⟨k, fun i => (q i : ℝ), φ, hq⟩
    have h1 := hR.hyperplaneDegree_eq sX n hn.le H
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [h1]
    refine hnn _ (add_nonneg ?_ hE)
    intro Γ
    simp only [Finsupp.smul_apply, Divisor.coeff_toRDivisor, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) ?_
    have h0 : (0 : ℤ) ≤ H' Γ := hH'0 Γ
    exact Int.cast_nonneg h0
  by_contra hneg
  rw [not_le] at hneg
  set a := hyperplaneDegree sX n hn.le H P
  set b := hyperplaneDegree sX n hn.le H (Divisor.toRDivisor H)
  have hb : 0 < |b| + 1 := by positivity
  have hε : 0 < -a / (2 * (|b| + 1)) := by
    apply div_pos (by linarith) (by positivity)
  have h := key _ hε
  have h2 : (-a / (2 * (|b| + 1))) * (|b| + 1) = -a / 2 := by field_simp
  have h3 : b ≤ |b| := le_abs_self b
  have h4 : (-a / (2 * (|b| + 1))) * b ≤ (-a / (2 * (|b| + 1))) * (|b| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  linarith

end MMP.Mori.RDivisor

end
