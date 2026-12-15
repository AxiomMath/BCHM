module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Continuity
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# The numerical order of a big divisor is its asymptotic order

Let `X` be a smooth projective variety over `ℂ`, `L` a big `ℝ`-divisor on `X` and `E` a divisor
over `X`. Then Nakayama's numerical order `σ_E(L)` equals the asymptotic order
`o_E(L) = inf {ord_E(D) | D ≥ 0, D ∼_ℚ L}`.

## Main results

* `DivisorOver.sigma_eq_asymptoticOrder_of_isBigOver`: `σ_E(L) = o_E(L)` for a big `L`.

## Implementation notes

The infimum `inf {ord_E(D) | D an effective ℝ-divisor with D ∼_ℚ L}` is, by definition, the
asymptotic order `DivisorOver.asymptoticOrder`, the infimum of `ENNReal.ofReal (E.ord D)` over the
`ℚ`-linear system `RDivisor.rationalLinearSystem`; both sides take values in `ℝ≥0∞`. Bigness is
`RDivisor.IsBigOver` along the structure morphism `sX : X ⟶ Spec ℂ`, which contains the
projectivity of `sX`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` are those under which `σ_E` and `o_E`
are defined.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14, Math. Soc. Japan, 2004, III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace MMP.Mori.DivisorOver

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `L` a big
`ℝ`-divisor on `X` and `E` a divisor over `X`. Then Nakayama's numerical order `σ_E(L)` equals
the asymptotic order `o_E(L) = inf {ord_E(D) | D ≥ 0, D ∼_ℚ L}`. -/
@[mmp "lem_nak_sigma_big_asymptotic_order"]
public theorem sigma_eq_asymptoticOrder_of_isBigOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {L : RDivisor X} (hL : L.IsBigOver sX) :
    E.sigma L = E.asymptoticOrder L := by
  classical
  have hX : IsGrothendieckProjective sX := hL.1
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ D : RDivisor X, Flips.IsCartierCombination D := fun D => by
    have := Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart
    exact this D
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    have h := asymptoticOrder_add_le E (hCC L) (hCC A)
    rw [asymptoticOrder_eq_zero_of_isRelativelyAmple hX E hA, add_zero] at h
    exact h
  · obtain ⟨N, ι, H, -, -, hH, -⟩ :=
      Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hX
    have hcont := continuousAt_asymptoticOrder_add_sum_smul E hL
      (ι := Unit) (fun _ => Divisor.toRDivisor H)
    have hmap : Tendsto (fun ε : ℝ => (fun _ : Unit => ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (0 : Unit → ℝ)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous (fun ε : ℝ => (fun _ : Unit => ε)) := continuous_pi fun _ => continuous_id
      exact this.tendsto 0
    have hlim := (hcont.tendsto.comp hmap)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hamp : Flips.IsRelativelyAmple sX (ε • Divisor.toRDivisor H) :=
      ⟨1, fun _ => ε, fun _ => H, le_rfl, fun _ => hε, fun _ => hH, by simp⟩
    refine le_iSup₂_of_le (ε • Divisor.toRDivisor H) hamp ?_
    simp

end MMP.Mori.DivisorOver

end
