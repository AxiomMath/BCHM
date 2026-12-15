module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RealHomogeneous

/-!
# Homogeneity of the numerical order

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X`, `D` a pseudo-effective
`ℝ`-divisor on `X` and `t > 0` a real number. Then Nakayama's numerical order
`σ_E(D) = sup {o_E(D + A) | A ample}` (`Mori.DivisorOver.sigma`) is positively homogeneous:
`σ_E(t D) = t · σ_E(D)`.

Since `A ↦ t⁻¹ A` is a bijection of the ample `ℝ`-divisors and `D + t⁻¹ A` is big,
`o_E(t D + A) = o_E(t (D + t⁻¹ A)) = t · o_E(D + t⁻¹ A)` by real homogeneity of the asymptotic
order on big divisors (`Mori.DivisorOver.asymptoticOrder_smul_of_isBigOver`); taking the supremum
over `A` gives the claim.

## Main results

* `Mori.DivisorOver.sigma_smul`: `σ_E(t • D) = t · σ_E(D)` for a pseudo-effective `ℝ`-divisor `D`
  and a real `t > 0`.

## Implementation notes

The numerical order takes values in `ℝ≥0∞`, so the factor `t` enters as `ENNReal.ofReal t`.
Varieties are over `ℂ`, so `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. Pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14, Mathematical Society of
  Japan, 2004, III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

namespace MMP.Mori.DivisorOver

/-- **Homogeneity of the numerical order.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `E` a divisor over `X`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`t > 0` real. Then `σ_E(t • D) = t · σ_E(D)`. -/
@[mmp "lem_nak_sigma_homogeneous"]
public theorem sigma_smul {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver ℂ sX) {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) {t : ℝ}
    (ht : 0 < t) :
    E.sigma (t • D) = ENNReal.ofReal t * E.sigma D := by
  have hamp : ∀ {c : ℝ}, 0 < c → ∀ {A : RDivisor X}, MMP.Flips.IsRelativelyAmple sX A →
      MMP.Flips.IsRelativelyAmple sX (c • A) := by
    intro c hc A hA
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have hbig : ∀ {A : RDivisor X}, MMP.Flips.IsRelativelyAmple sX A →
      ∀ ε : ℝ, 0 < ε → (D + ε • A).IsBigOver sX := fun hA ε hε => hD.2 _ hA ε hε
  apply le_antisymm
  · unfold sigma
    refine iSup₂_le fun A hA => ?_
    have h1 : t • D + A = t • (D + t⁻¹ • A) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [h1, asymptoticOrder_smul_of_isBigOver E (hbig hA _ ht') ht]
    gcongr
    exact le_iSup₂_of_le (t⁻¹ • A) (hamp ht' hA) le_rfl
  · unfold sigma
    rw [ENNReal.mul_iSup]
    refine iSup_le fun A => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hA => ?_
    have hb : (D + A).IsBigOver sX := by simpa using hbig hA 1 one_pos
    rw [← asymptoticOrder_smul_of_isBigOver E hb ht, smul_add]
    exact le_iSup₂_of_le (t • A) (hamp ht hA) le_rfl

end MMP.Mori.DivisorOver
