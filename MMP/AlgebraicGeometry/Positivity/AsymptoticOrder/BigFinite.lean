module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma

/-!
# Big divisors have finite asymptotic order

Let `X` be a smooth projective variety over `ℂ`, `D` a big `ℝ`-divisor on `X` and `E` a divisor
over `X`. Then the asymptotic order $o_E(D)$ of `D` along `E` is finite.

## Main results

* `Mori.DivisorOver.asymptoticOrder_lt_top_of_isBigOver`: $o_E(D) < \infty$ for a big `D`.

## Implementation notes

The asymptotic order `Mori.DivisorOver.asymptoticOrder` takes values in `ℝ≥0∞`, so finiteness is
`< ⊤`. Bigness is `Mori.RDivisor.IsBigOver` along the structure morphism `sX : X ⟶ Spec ℂ`, which
contains the projectivity of `sX`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The
instances `IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` are those under which the
asymptotic order is defined.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), Chapter III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a big
`ℝ`-divisor on `X` and `E` a divisor over `X`. Then the asymptotic order $o_E(D)$ is finite. -/
@[mmp "lem_nak_order_big_finite"]
public theorem asymptoticOrder_lt_top_of_isBigOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) :
    E.asymptoticOrder D < ⊤ := by
  obtain ⟨m, hm, H, hH0, -, E', hE', k, q, φ, hq⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hmem : ((m : ℝ)⁻¹ • Divisor.toRDivisor H + E') ∈ D.rationalLinearSystem := by
    refine ⟨?_, k, fun i => -q i, φ, ?_⟩
    · have : (0 : RDivisor X) ≤ Divisor.toRDivisor H := by
        intro p
        have h1 : (0 : ℤ) ≤ H.coeff p := hH0 p
        have h2 := Divisor.coeff_toRDivisor H p
        change (0 : ℝ) ≤ (Divisor.toRDivisor H).coeff p
        rw [h2]
        exact_mod_cast h1
      have hm' : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      exact add_nonneg (smul_nonneg hm' this) hE'
    · rw [← neg_sub, hq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun D' (_ : D' ∈ D.rationalLinearSystem) => ENNReal.ofReal (E.ord D')) _ hmem)
    ENNReal.ofReal_lt_top

end MMP.Mori.DivisorOver

end
