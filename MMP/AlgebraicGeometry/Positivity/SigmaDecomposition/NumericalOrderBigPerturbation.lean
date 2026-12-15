module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.BigSmul
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Numerical
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.Intersection.RLinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# The numerical order as a limit of perturbations by a big divisor

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective and `B` a big
`ℝ`-divisor on `X`, and `E` a divisor over `X`. Then Nakayama's numerical order is the limit
`σ_E(D) = lim_{ε → 0⁺} o_E(D + ε B)` in `[0, +∞]`.

For `ε > 0` the divisor `D + ε B` is big. Writing `B ∼_ℚ (1/m) H + F` with `H` ample Cartier and
`F ≥ 0` gives `o_E(D + ε B) ≤ o_E(D + (ε/m) H) + ε ord_E(F) ≤ σ_E(D) + ε ord_E(F)`, so the
`lim sup` is at most `σ_E(D)`. Conversely, for an ample `A`, `A - ε B` is ample for small `ε > 0`,
and subadditivity together with `o_E(A - ε B) = 0` gives `o_E(D + A) ≤ o_E(D + ε B)`; so the
`lim inf` is at least every `o_E(D + A)`, that is, at least `σ_E(D)`.

## Main results

* `tendsto_asymptoticOrder_add_smul_of_isBigOver`: `o_E(D + ε B) → σ_E(D)` as `ε → 0⁺`, for `D`
  pseudo-effective and `B` big.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. Projectivity of `X` is not a separate
hypothesis: it is part of both `RDivisor.IsBigOver` and `RDivisor.IsPseudoEffectiveOver`. The
instances `IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` are assumed because the
asymptotic order is stated under them. The limit is a `Filter.Tendsto` along `𝓝[>] 0` in
`ℝ≥0∞ = [0, +∞]` with its order topology.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), Chapter III.1
-/

open CategoryTheory AlgebraicGeometry Filter Topology

namespace MMP.Mori.DivisorOver

/-- **Perturbation by a big divisor.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `E` a divisor over `X`, `D` a pseudo-effective and `B` a big `ℝ`-divisor
on `X`. Then `o_E(D + ε B) → σ_E(D)` in `[0, +∞]` as `ε → 0⁺`. -/
@[mmp "lem_nak_sigma_big_perturbation"]
public theorem tendsto_asymptoticOrder_add_smul_of_isBigOver {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D B : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (hB : B.IsBigOver sX) :
    Tendsto (fun ε : ℝ => E.asymptoticOrder (D + ε • B)) (𝓝[>] 0) (𝓝 (E.sigma D)) := by
  classical
  have hX : IsGrothendieckProjective sX := hB.1
  haveI : IsProper sX := hX.isProper
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI hBv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed _
  have hfs : sX ≫ 𝟙 (Spec (.of ℂ)) = sX := Category.comp_id _
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hBn : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := ⟨hBv, inferInstance⟩
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ D : RDivisor X, Flips.IsCartierCombination D := fun D => by
    have := Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart
    exact this D
  have hzero : ∀ {A : RDivisor X}, Flips.IsRelativelyAmple sX A → E.asymptoticOrder A = 0 :=
    fun h => asymptoticOrder_eq_zero_of_isRelativelyAmple hX E h
  obtain ⟨m, hm, H, -, hH, F, hF0, k, q, φ, hq⟩ :=
    hB.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hmR : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hm)
  set c : ENNReal := ENNReal.ofReal (E.ord F) with hc
  have hcne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hup : ∀ ε : ℝ, 0 < ε →
      E.asymptoticOrder (D + ε • B) ≤ E.sigma D + ENNReal.ofReal ε * c := by
    intro ε hε
    have hbig : (D + ε • B).IsBigOver sX := by
      have := (hB.smul hε).add_of_isPseudoEffectiveOver hD
      rwa [add_comm] at this
    have hamp : Flips.IsRelativelyAmple sX ((ε * (m : ℝ)⁻¹) • Divisor.toRDivisor H) :=
      ⟨1, fun _ => ε * (m : ℝ)⁻¹, fun _ => H, le_rfl, fun _ => mul_pos hε hmR, fun _ => hH,
        by simp⟩
    have hRL : ((D + (ε * (m : ℝ)⁻¹) • Divisor.toRDivisor H) + ε • F).RLinearlyEquivalent
        (D + ε • B) := by
      refine ⟨k, fun i => -(ε * (q i : ℝ)), φ, ?_⟩
      have h : ((D + (ε * (m : ℝ)⁻¹) • Divisor.toRDivisor H) + ε • F) - (D + ε • B) =
          (-ε) • (B - ((m : ℝ)⁻¹ • Divisor.toRDivisor H + F)) := by module
      rw [h, hq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_mul]
    have hnum := asymptoticOrder_eq_of_isWeilNumericallyEquivalentOver E hbig
      (RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver sX sX hRL)
    rw [← hnum]
    refine (asymptoticOrder_add_le E (hCC _) (hCC _)).trans (add_le_add ?_ ?_)
    · exact le_iSup₂_of_le _ hamp le_rfl
    · have hmem : ε • F ∈ (ε • F).rationalLinearSystem :=
        ⟨smul_nonneg hε.le hF0, 0, Fin.elim0, Fin.elim0, by simp⟩
      refine (iInf₂_le (ε • F) hmem).trans ?_
      have hl := ord_smul_add_smul E (hCC F) (hCC F) ε 0
      simp only [zero_smul, add_zero, zero_mul] at hl
      rw [hl, hc, ENNReal.ofReal_mul hε.le]
  have hlim : Tendsto (fun ε : ℝ => E.sigma D + ENNReal.ofReal ε * c) (𝓝[>] 0)
      (𝓝 (E.sigma D)) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hcne)
    have h3 := (tendsto_const_nhds (x := E.sigma D)).add h2
    simpa using h3
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold sigma at ha
    simp only [lt_iSup_iff] at ha
    obtain ⟨A', hA', ha⟩ := ha
    obtain ⟨δ, hδ, hδamp⟩ := Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
      (𝟙 (Spec (.of ℂ))) hXn hBn sX hfs hA' (ι := Unit) (fun _ => B) (fun _ => hCC _)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have h := hδamp (fun _ => -ε) (fun _ => by
      rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
    have h' : Flips.IsRelativelyAmple sX (A' + (-ε) • B) := by
      simpa only [Finset.univ_unique, Finset.sum_singleton] using h
    have := asymptoticOrder_add_le E (hCC (D + ε • B)) (hCC (A' + (-ε) • B))
    rw [hzero h', add_zero] at this
    have heq : D + ε • B + (A' + (-ε) • B) = D + A' := by
      rw [neg_smul]; abel
    rw [heq] at this
    exact lt_of_lt_of_le ha this
  · have := (tendsto_order.1 hlim).2 a ha
    filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0
    exact lt_of_le_of_lt (hup ε hε0) hε

end MMP.Mori.DivisorOver
