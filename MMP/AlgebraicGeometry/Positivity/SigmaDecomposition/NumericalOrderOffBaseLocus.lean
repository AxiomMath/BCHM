module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RealRepresentativeBound
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderZeroOffSupport
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderLimit
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# The numerical order vanishes off the stable base loci of small ample twists

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective and `A` an ample
`ℝ`-divisor on `X`, and `E` a divisor over `X` whose center `Center_X(E)` is contained in none of
the stable base loci `𝐁(D + (1/m) A)`, `m ≥ 1`. Then Nakayama's numerical order vanishes:
`σ_E(D) = 0`.

For each `m` some effective `C_m ∼_ℝ D + (1/m) A` has support not containing `Center_X(E)`, so
`o_E(D + (1/m) A) ≤ ord_E(C_m) = 0`, as `D + (1/m) A` is big; and `σ_E(D)` is the limit of
`o_E(D + ε A)` as `ε → 0⁺`.

## Main results

* `DivisorOver.sigma_eq_zero_of_not_center_subset_stableBaseLocusOver`: `σ_E(D) = 0`
  when `Center_X(E) ⊄ 𝐁(D + (1/m) A)` for every integer `m ≥ 1`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. Pseudo-effectivity is
`RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`, and ampleness
of `A` is `Flips.IsRelativelyAmple` along `sX`. The stable base locus is
`RDivisor.stableBaseLocusOver` along `sX`, and the center is compared with it as subsets of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace MMP.Mori.DivisorOver

/-- **`σ` vanishes off the stable base loci of small ample twists.** Let `X` be a smooth
projective variety over `ℂ`, `D` a pseudo-effective and `A` an ample `ℝ`-divisor on `X`, and `E` a
divisor over `X` with `Center_X(E) ⊄ 𝐁(D + (1/m) A)` for every integer `m ≥ 1`. Then
`σ_E(D) = 0`. -/
@[mmp "lem_nak_sigma_off_base_locus"]
public theorem sigma_eq_zero_of_not_center_subset_stableBaseLocusOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D A : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (hA : Flips.IsRelativelyAmple sX A)
    (hE : ∀ m : ℕ, 1 ≤ m →
      ¬ (E.center : Set X) ⊆ (RDivisor.stableBaseLocusOver sX (D + (1 / (m : ℝ)) • A) : Set X)) :
    E.sigma D = 0 := by
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  have hzero : ∀ m : ℕ, 1 ≤ m →
      E.asymptoticOrder (D + (1 / (m : ℝ)) • A) = 0 := by
    intro m hm
    have hmpos : (0 : ℝ) < 1 / (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hbig := hD.2 A hA _ hmpos
    have h1 := hE m hm
    have h2 : ∃ C ∈ RDivisor.realLinearSystemOver sX (D + (1 / (m : ℝ)) • A),
        ¬ (E.center : Set X) ⊆ (DivisorWithCoeffs.supp C : Set X) := by
      by_contra hcon
      push Not at hcon
      apply h1
      unfold RDivisor.stableBaseLocusOver
      rw [TopologicalSpace.Closeds.coe_iInf]
      refine Set.subset_iInter fun C => ?_
      rw [TopologicalSpace.Closeds.coe_iInf]
      exact Set.subset_iInter fun hC => hcon C hC
    obtain ⟨C, ⟨hC0, hCeq⟩, hCs⟩ := h2
    have hCeq' := (RDivisor.rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX _ _).1 hCeq
    have hle := asymptoticOrder_le_ord_of_rLinearlyEquivalent E hbig hC0 hCeq'
    rw [ord_eq_zero_of_not_center_subset_supp E hC0 hCs] at hle
    simpa using hle
  have hlim := tendsto_asymptoticOrder_add_smul hD.1 E D hA
  have hseq : Tendsto (fun m : ℕ => (1 / (m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simpa using this
  have h3 := hlim.comp hseq
  have h4 : Tendsto (fun m : ℕ => E.asymptoticOrder (D + (1 / (m : ℝ)) • A)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hzero m hm).symm
  exact tendsto_nhds_unique h3 h4

end MMP.Mori.DivisorOver

end
