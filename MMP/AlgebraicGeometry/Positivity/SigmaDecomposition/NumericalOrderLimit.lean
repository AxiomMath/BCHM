module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# The numerical order as a limit of asymptotic orders

Let `X` be a smooth projective variety over `ℂ`, `D` an `ℝ`-divisor, `A` an ample `ℝ`-divisor on
`X` and `E` a divisor over `X`. Then Nakayama's numerical order
`σ_E(D) = sup {o_E(D + A') | A' ample}` (`Mori.DivisorOver.sigma`) is the limit
`σ_E(D) = lim_{ε → 0⁺} o_E(D + ε A)` in `[0, +∞]`. In particular it does not depend on the choice
of the ample divisor `A`.

By subadditivity of the asymptotic order and the vanishing of `o_E` on ample divisors, the map
`ε ↦ o_E(D + ε A)` is non-increasing on `(0, ∞)`, so its limit at `0⁺` exists and is the supremum
`sup_{ε > 0} o_E(D + ε A) ≤ σ_E(D)`. Conversely, for an ample `A'` there is `ε > 0` with
`A' - ε A` ample, whence `o_E(D + A') ≤ o_E(D + ε A)`.

## Main results

* `Mori.DivisorOver.tendsto_asymptoticOrder_add_smul`:
  `o_E(D + ε A) → σ_E(D)` as `ε → 0⁺`.

## Implementation notes

In Nakayama's *Zariski-decomposition and abundance*, III.1, `D` is assumed pseudo-effective,
whereas `Mori.DivisorOver.tendsto_asymptoticOrder_add_smul` holds for every `ℝ`-divisor `D`: for
`D` not pseudo-effective both `σ_E(D)` and `o_E(D + ε A)` are `+∞`.

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX` and projectivity is
`IsGrothendieckProjective sX`. Ampleness of `A` is `Flips.IsRelativelyAmple` for `sX`. The limit
is a `Filter.Tendsto` statement along `𝓝[>] 0` with values in `ℝ≥0∞`, which includes the existence
of the limit.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14, 2004, III.1
-/

open CategoryTheory AlgebraicGeometry Filter Topology

namespace MMP.Mori.DivisorOver

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety' {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

private theorem isRelativelyAmple_smul' {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : Y ⟶ Z} {A : RDivisor Y}
    (hA : Flips.IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) :
    Flips.IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, c • r, L, hm, fun j => mul_pos hc (hr j), hL, by
    simp [Finset.smul_sum, smul_smul]⟩

/-- **The numerical order is a limit.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `D` an `ℝ`-divisor and `A` an ample `ℝ`-divisor on `X`, and `E` a divisor
over `X`. Then `o_E(D + ε A) → σ_E(D)` in `[0, +∞]` as `ε → 0⁺`. -/
@[mmp "lem_nak_sigma_limit"]
public theorem tendsto_asymptoticOrder_add_smul {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (hX : IsGrothendieckProjective sX) (E : DivisorOver ℂ sX) (D : RDivisor X)
    {A : RDivisor X} (hA : Flips.IsRelativelyAmple sX A) :
    Tendsto (fun ε : ℝ => E.asymptoticOrder (D + ε • A)) (𝓝[>] 0) (𝓝 (E.sigma D)) := by
  classical
  haveI : IsProper sX := hX.isProper
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI hBv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed _
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hBn : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := ⟨hBv, inferInstance⟩
  have hCC := isCartierCombination_of_isSmoothVariety' sX
  have hzero : ∀ {B : RDivisor X}, Flips.IsRelativelyAmple sX B → E.asymptoticOrder B = 0 :=
    fun h => asymptoticOrder_eq_zero_of_isRelativelyAmple hX E h
  have hanti : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ →
      E.asymptoticOrder (D + ε₂ • A) ≤ E.asymptoticOrder (D + ε₁ • A) := by
    intro ε₁ ε₂ h₁ h₁₂
    rcases h₁₂.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hamp : Flips.IsRelativelyAmple sX ((ε₂ - ε₁) • A) :=
      isRelativelyAmple_smul' hA (sub_pos.2 hlt)
    have := asymptoticOrder_add_le E (hCC (D + ε₁ • A)) (hCC ((ε₂ - ε₁) • A))
    rw [hzero hamp, add_zero] at this
    have heq : D + ε₁ • A + (ε₂ - ε₁) • A = D + ε₂ • A := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rwa [heq] at this
  have hpert : ∀ A' : RDivisor X, Flips.IsRelativelyAmple sX A' →
      ∃ ε : ℝ, 0 < ε ∧ E.asymptoticOrder (D + A') ≤ E.asymptoticOrder (D + ε • A) := by
    intro A' hA'
    obtain ⟨δ, hδ, hδamp⟩ := Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
      (𝟙 (Spec (.of ℂ))) hXn hBn sX (Category.comp_id _) hA' (ι := Unit) (fun _ => A) (fun _ => hCC _)
    have h' : Flips.IsRelativelyAmple sX (A' + (-(δ / 2)) • A) := by
      simpa only [Finset.univ_unique, Finset.sum_singleton] using hδamp (fun _ => -(δ / 2))
        (fun _ => by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    refine ⟨δ / 2, by positivity, ?_⟩
    have := asymptoticOrder_add_le E (hCC (D + (δ / 2) • A)) (hCC (A' + (-(δ / 2)) • A))
    rw [hzero h', add_zero] at this
    have heq : D + (δ / 2) • A + (A' + (-(δ / 2)) • A) = D + A' := by
      rw [neg_smul]; abel
    rwa [heq] at this
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · simp only [sigma, lt_iSup_iff] at hb
    obtain ⟨A', hA', hb⟩ := hb
    obtain ⟨ε₀, hε₀, hle⟩ := hpert A' hA'
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact lt_of_lt_of_le hb (hle.trans (hanti ε ε₀ hε.1 hε.2.le))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_of_le_of_lt (le_iSup₂_of_le (ε • A) (isRelativelyAmple_smul' hA hε) le_rfl) hb

end MMP.Mori.DivisorOver
