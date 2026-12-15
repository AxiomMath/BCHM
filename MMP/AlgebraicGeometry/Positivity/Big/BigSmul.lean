module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig

/-!
# Positive multiples of big divisors are big

Let `X` be a smooth projective variety over `ℂ`, `D` a big `ℝ`-divisor on `X` and `t > 0` a
real number. Then `t • D` is big. By Kodaira's lemma
(`IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg`), `D ∼_ℚ (1/m) H + E` with `H` an
ample Cartier divisor and `E ≥ 0`; scaling the relation by `t` gives `t • D ∼_ℝ (t/m) H + t • E`,
which is ample plus effective, hence big by `isBigOver_of_rLinearlyEquivalent_ample_add_nonneg`.

## Main results

* `IsBigOver.smul`: a positive real multiple of a big `ℝ`-divisor is big.

## Implementation notes

Bigness is `IsBigOver` for the structure morphism `sX : X ⟶ Spec ℂ`, whose projectivity is part
of that predicate. The hypotheses on `X` are those under which Kodaira's lemma is available: `X`
is a smooth variety over `ℂ`, locally Noetherian, quasi-compact and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Positive multiples of big divisors are big.** Let `X` be a smooth projective variety over
`ℂ` with structure morphism `sX`, `D` a big `ℝ`-divisor on `X` and `t > 0`. Then `t • D` is
big. -/
@[mmp "lem_nak_big_scale"]
public theorem IsBigOver.smul {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {D : RDivisor X}
    (hD : D.IsBigOver sX) {t : ℝ} (ht : 0 < t) :
    (t • D).IsBigOver sX := by
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨m, hm, H, -, hH, E, hE, k, q, φ, hq⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hm' : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hm)
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1
    (A := (t * (m : ℝ)⁻¹) • Divisor.toRDivisor H) (E := t • E) ?_ ?_ ?_
  · refine ⟨1, fun _ => t * (m : ℝ)⁻¹, fun _ => H, le_rfl, fun _ => mul_pos ht hm',
      fun _ => hH, ?_⟩
    simp
  · exact smul_nonneg ht.le hE
  · refine ⟨k, fun i => t * (q i : ℝ), φ, ?_⟩
    have h := congrArg (fun x => t • x) hq
    simp only [Finset.smul_sum, smul_smul] at h
    rw [smul_sub] at h
    simp only [smul_add, smul_smul] at h
    simpa only [smul_add, smul_smul] using h

end MMP.Mori.RDivisor
