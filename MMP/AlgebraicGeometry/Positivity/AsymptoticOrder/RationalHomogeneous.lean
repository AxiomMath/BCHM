module
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Rational homogeneity of the asymptotic order

Let `X` be a normal variety, `E` a divisor over `X` and `D` an `ℝ`-divisor on `X`. For every
rational number `q > 0`, the asymptotic order (`DivisorOver.asymptoticOrder`) satisfies
`o_E(qD) = q · o_E(D)`. Indeed `D' ↦ qD'` is a bijection `|D|_ℚ → |qD|_ℚ`, and
`ord_E(qD') = q · ord_E(D')`.

## Main results

* `DivisorOver.asymptoticOrder_ratCast_smul`: `o_E(qD) = q · o_E(D)` for rational `q > 0`.

## Implementation notes

The asymptotic order takes values in `ℝ≥0∞`, so the factor `q` enters as `ENNReal.ofReal q`.
When `|D|_ℚ` is empty both sides are `⊤`. The statement needs no `ℝ`-Cartier hypothesis on `D`.
In [Nakayama2004, III.1] `X` is a smooth projective complex variety; here `X` is a locally
Noetherian, quasi-compact, normal scheme over a field `k`, as in `DivisorOver.asymptoticOrder`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem qLinearlyEquivalent_ratCast_smul {D D' : RDivisor X} (r : ℚ)
    (h : D.QLinearlyEquivalent D') : ((r : ℝ) • D).QLinearlyEquivalent ((r : ℝ) • D') := by
  obtain ⟨n, c, φ, hc⟩ := h
  refine ⟨n, fun i => r * c i, φ, ?_⟩
  rw [← smul_sub, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  push_cast
  rfl

private theorem mem_rationalLinearSystem_ratCast_smul {D D' : RDivisor X} {r : ℚ} (hr : 0 < r)
    (h : D' ∈ D.rationalLinearSystem) : ((r : ℝ) • D') ∈ ((r : ℝ) • D).rationalLinearSystem := by
  refine ⟨?_, qLinearlyEquivalent_ratCast_smul r h.2⟩
  have : (0 : ℝ) ≤ r := by exact_mod_cast hr.le
  exact smul_nonneg this h.1

private theorem ord_real_smul (E : DivisorOver k sX) (D : RDivisor X) {a : ℝ} (ha : a ≠ 0) :
    E.ord (a • D) = a * E.ord D := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have key : ∀ {D : RDivisor X} {G : RDivisor E.Y},
      MMP.Flips.IsRCartierPullback E.f D G → E.ord D = G.coeff E.E := by
    intro D G hG
    have h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G := ⟨G, hG⟩
    unfold ord
    rw [dif_pos h, MMP.Flips.IsRCartierPullback.eq E.f h.choose_spec hG]
  have scale : ∀ {D : RDivisor X} {G : RDivisor E.Y} (b : ℝ),
      MMP.Flips.IsRCartierPullback E.f D G → MMP.Flips.IsRCartierPullback E.f (b • D) (b • G) := by
    intro D G b hG
    simpa using MMP.Flips.IsRCartierPullback.smul_add_smul hG hG b 0
  by_cases h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G
  · obtain ⟨G, hG⟩ := h
    rw [key (scale a hG), key hG]
    simp [MMP.Mori.DivisorWithCoeffs.coeff_apply]
  · have h' : ¬ ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f (a • D) G := by
      rintro ⟨G, hG⟩
      refine h ⟨a⁻¹ • G, ?_⟩
      simpa [smul_smul, inv_mul_cancel₀ ha] using scale a⁻¹ hG
    have h0 : E.ord D = 0 := by unfold ord; rw [dif_neg h]
    have h0' : E.ord (a • D) = 0 := by unfold ord; rw [dif_neg h']
    rw [h0, h0']; simp

/-- **Rational homogeneity of the asymptotic order.** For a divisor `E` over `X`, an `ℝ`-divisor
`D` on `X` and a rational number `q > 0`, `o_E(qD) = q · o_E(D)`. -/
@[mmp "lem_nak_order_rational_homogeneous"]
public theorem asymptoticOrder_ratCast_smul (E : DivisorOver k sX) (D : RDivisor X) {q : ℚ}
    (hq : 0 < q) :
    E.asymptoticOrder ((q : ℝ) • D) = ENNReal.ofReal (q : ℝ) * E.asymptoticOrder D := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq' : (0 : ℚ) < q⁻¹ := inv_pos.2 hq
  have hne : ENNReal.ofReal (q : ℝ) ≠ 0 := by simpa using hqR
  have hnt : ENNReal.ofReal (q : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold asymptoticOrder
  simp_rw [ENNReal.mul_iInf_of_ne hne hnt]
  apply le_antisymm
  · refine le_iInf₂ fun D' hD' => ?_
    refine (iInf₂_le ((q : ℝ) • D') (mem_rationalLinearSystem_ratCast_smul hq hD')).trans ?_
    rw [ord_real_smul E D' hqR.ne', ENNReal.ofReal_mul hqR.le]
  · refine le_iInf₂ fun D'' hD'' => ?_
    have hm := mem_rationalLinearSystem_ratCast_smul hq' hD''
    have e : ((q⁻¹ : ℚ) : ℝ) • ((q : ℝ) • D) = D := by
      rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hqR.ne', one_smul]
    rw [e] at hm
    refine (iInf₂_le _ hm).trans_eq ?_
    have hord : E.ord D'' = (q : ℝ) * E.ord (((q⁻¹ : ℚ) : ℝ) • D'') := by
      rw [ord_real_smul E D'' (by exact_mod_cast hq'.ne'), ← mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ hqR.ne', one_mul]
    rw [hord, ENNReal.ofReal_mul hqR.le]

end MMP.Mori.DivisorOver
