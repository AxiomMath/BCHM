module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RationalLinearSystemOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalenceOverPoint

/-!
# Big divisors have effective `ℚ`-linear representatives

Let `X` be a smooth projective variety over `ℂ` and `L` a big `ℝ`-divisor on `X`. Then the
`ℚ`-linear system `𝔈(L) = |L|_ℚ` of effective `ℝ`-divisors `ℚ`-linearly equivalent to `L` is
nonempty. By Kodaira's lemma, `RDivisor.IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg`,
one has `L ∼_ℚ (1/m) H + E` with `H` an effective ample Cartier divisor and `E ≥ 0`, and
`(1/m) H + E` is such a representative.

## Main results

* `RDivisor.IsBigOver.rationalLinearSystemOver_nonempty`: `𝔈(L) ≠ ∅` for `L` big.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`; smoothness is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec ℂ`, and the instances
`IsLocallyNoetherian X`, `CompactSpace X`, `IsNormal X` under which divisors are defined are
assumed alongside it. Bigness `RDivisor.IsBigOver` along `sX` contains the projectivity of `sX`.
The set `𝔈(L)` is `RDivisor.rationalLinearSystemOver sX L`, and `𝔈(L) ≠ ∅` is stated as
`Set.Nonempty`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX` and `L` a big
`ℝ`-divisor on `X`. Then `𝔈(L) = |L|_ℚ`, the set of effective `ℝ`-divisors `ℚ`-linearly
equivalent to `L`, is nonempty. -/
@[mmp "lem_ami_big_q_effective"]
public theorem IsBigOver.rationalLinearSystemOver_nonempty {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {L : RDivisor X} (hL : L.IsBigOver sX) :
    (rationalLinearSystemOver sX L).Nonempty := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨m, -, H, hH0, -, E, hE, k, q, φ, hq⟩ :=
    hL.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  refine ⟨(m : ℝ)⁻¹ • Divisor.toRDivisor H + E, ?_, ?_⟩
  · have h1 : 0 ≤ Divisor.toRDivisor H := by
      intro P
      have := hH0 P
      simp only [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffs,
        DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply] at this ⊢
      show (0 : ℝ) ≤ ((H P : ℤ) : ℝ)
      exact_mod_cast this
    exact add_nonneg (smul_nonneg (by positivity) h1) hE
  · refine (qLinearlyEquivalentOver_iff_qLinearlyEquivalent sX _ _).2 ?_
    refine ⟨k, fun i => -q i, φ, ?_⟩
    have : (m : ℝ)⁻¹ • Divisor.toRDivisor H + E - L =
        -(L - ((m : ℝ)⁻¹ • Divisor.toRDivisor H + E)) := by abel
    rw [this, hq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [neg_smul]

end MMP.Mori.RDivisor

end
