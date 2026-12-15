module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancySegment
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.SegmentRCartier
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence

/-!
# Non-klt centres along a segment of lc boundaries

Let `(X, Θ₁)` and `(X, Θ₂)` be log canonical pairs, `0 < t ≤ 1` and
`Θ_t = (1 - t) Θ₁ + t Θ₂`. Log discrepancies are affine along the segment,
`a_ℓ(F, X, Θ_t) = (1 - t) a_ℓ(F, X, Θ₁) + t a_ℓ(F, X, Θ₂)`, and both terms are `≥ 0`; so
`a_ℓ(F, X, Θ_t) ≤ 0` forces `a_ℓ(F, X, Θ₂) ≤ 0`. Hence every non-klt centre of `(X, Θ_t)` is a
non-klt centre of `(X, Θ₂)`.

## Main results

* `BCHM.IsNonKltCentre.of_smul_add_smul`: a non-klt centre of `(X, (1 - t) Θ₁ + t Θ₂)` is a
  non-klt centre of `(X, Θ₂)`, for lc pairs `(X, Θ₁)`, `(X, Θ₂)` and `0 < t ≤ 1`.

## Implementation notes

Log canonicity is `Flips.IsLogCanonical`, computed with one canonical divisor `K` of dimension
`n` for both boundaries; it contains the log pair condition. A non-klt centre
(`BCHM.IsNonKltCentre`) is witnessed by a log discrepancy computed with some canonical divisor,
which need not be `K`. The base field is perfect, so that the log discrepancy does not depend on
the canonical divisor it is computed with; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Non-klt centres along a segment of lc boundaries.** Let `(X, Θ₁)` and `(X, Θ₂)` be log
canonical pairs over a perfect field, computed with a canonical divisor `K`, and let
`0 < t ≤ 1`. Every non-klt centre of `(X, (1 - t) Θ₁ + t Θ₂)` is a non-klt centre of
`(X, Θ₂)`. -/
@[mmp "lem_bcv_lc_combination_non_klt_centres"]
public theorem IsNonKltCentre.of_smul_add_smul
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {Θ₁ Θ₂ : RDivisor X}
    (hlc₁ : IsLogCanonical sX n K Θ₁) (hlc₂ : IsLogCanonical sX n K Θ₂)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) {W : Set X}
    (hW : IsNonKltCentre sX ((1 - t) • Θ₁ + t • Θ₂) W) :
    IsNonKltCentre sX Θ₂ W := by
  obtain ⟨-, F, n', K', b, hcen, hb, hb0⟩ := hW
  obtain ⟨-, hK, hKD₁, hpos₁⟩ := (isLogCanonical_iff_logDiscrepancy sX n K Θ₁).1 hlc₁
  obtain ⟨hlv₂, -, hKD₂, hpos₂⟩ := (isLogCanonical_iff_logDiscrepancy sX n K Θ₂).1 hlc₂
  have hX := hlv₂.isNormalVariety
  have hKt : IsCartierCombination
      (Divisor.toRDivisor K + ((1 - t) • Θ₁ + t • Θ₂)) :=
    MMP.Flips.IsCartierCombination.toRDivisor_add_segment hKD₁ hKD₂ t
  have hb' := Helpers_lem_bcv_non_klt_centres_strata.isLogDiscrepancy_of_canonical_aux hK hKt hb
  obtain ⟨b₁, hb₁⟩ := exists_isLogDiscrepancy_of_isCanonicalDivisor hX hK hKD₁ F
  obtain ⟨b₂, hb₂⟩ := exists_isLogDiscrepancy_of_isCanonicalDivisor hX hK hKD₂ F
  have hseg := IsLogDiscrepancy.one_sub_smul_add_smul hb₁ hb₂ t
  have hbeq : b = (1 - t) * b₁ + t * b₂ := by
    obtain ⟨a, ha, rfl⟩ := hb'
    obtain ⟨a', ha', h'⟩ := hseg
    rw [h', ha.eq ha']
  have hc := Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' F
  have h1 := hpos₁ _ hc b₁ hb₁
  have h2 := hpos₂ _ hc b₂ hb₂
  have hb₂0 : b₂ ≤ 0 := by
    have : t * b₂ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 ht₁) h1]
    exact nonpos_of_mul_nonpos_right this ht₀
  refine ⟨⟨hX, fun E => ?_, n, K, hK, hKD₂⟩, F, n, K, b₂, hcen, hb₂, hb₂0⟩
  exact (hlv₂.isBoundary E).1

end MMP.BCHM
