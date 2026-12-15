module
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# The round down of a combination of boundaries

Let `Θ₁, Θ₂` be boundaries on `X` such that every component of `⌊Θ₂⌋` has coefficient `1` in
`Θ₁`. For `0 < t ≤ 1` the round down of `Θₜ = (1 - t) Θ₁ + t Θ₂` is `⌊Θ₂⌋`: a component of
`⌊Θ₂⌋` has coefficient `(1 - t) + t = 1` in `Θₜ`, and any other prime divisor has coefficient
`(1 - t) a + t b` with `0 ≤ a ≤ 1` and `0 ≤ b < 1`, which lies in `[0, 1)`.

## Main results

* `Flips.IsBoundary.roundDown_smul_add_smul`: `⌊(1 - t) Θ₁ + t Θ₂⌋ = ⌊Θ₂⌋`.

## Implementation notes

The statement is coefficientwise and uses nothing about `X`, so `X` is not assumed to be a
normal variety, as it is in [BCHM]. A component of `⌊Θ₂⌋` is a prime divisor in the support of
the divisor `Mori.DivisorWithCoeffs.roundDown Θ₂`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- Let `Θ₁, Θ₂` be boundaries on `X` such that every component of `⌊Θ₂⌋` has coefficient `1`
in `Θ₁`. Then for `0 < t ≤ 1`, `⌊(1 - t) Θ₁ + t Θ₂⌋ = ⌊Θ₂⌋`. -/
@[mmp "lem_bcv_dlt_combination_floor"]
public theorem IsBoundary.roundDown_smul_add_smul {X : Scheme.{u}} {Θ₁ Θ₂ : RDivisor X}
    (h₁ : IsBoundary Θ₁) (h₂ : IsBoundary Θ₂)
    (h : ∀ E ∈ (DivisorWithCoeffs.roundDown Θ₂).support, Θ₁.coeff E = 1)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    DivisorWithCoeffs.roundDown ((1 - t) • Θ₁ + t • Θ₂) = DivisorWithCoeffs.roundDown Θ₂ := by
  refine Finsupp.ext fun E => ?_
  have e1 := DivisorWithCoeffs.coeff_roundDown ((1 - t) • Θ₁ + t • Θ₂) E
  have e2 := DivisorWithCoeffs.coeff_roundDown Θ₂ E
  simp only [DivisorWithCoeffs.coeff_apply] at e1 e2
  have hc : ((1 - t) • Θ₁ + t • Θ₂) E = (1 - t) * Θ₁ E + t * Θ₂ E := by
    simp [Finsupp.add_apply, Finsupp.smul_apply]
  rw [e1, e2, hc]
  obtain ⟨a0, a1⟩ := h₁ E
  obtain ⟨b0, b1⟩ := h₂ E
  simp only [DivisorWithCoeffs.coeff_apply] at a0 a1 b0 b1
  rcases b1.lt_or_eq with hb | hb
  · have h1 : ⌊Θ₂ E⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨b0, by simpa using hb⟩
    have h2 : ⌊(1 - t) * Θ₁ E + t * Θ₂ E⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨by nlinarith, by nlinarith⟩
    rw [h1, h2]
  · have hfl : ⌊Θ₂ E⌋ = 1 := by rw [hb]; simp
    have hmem : E ∈ (DivisorWithCoeffs.roundDown Θ₂).support := by
      rw [Finsupp.mem_support_iff, e2, hfl]
      exact one_ne_zero
    have ha := h E hmem
    simp only [DivisorWithCoeffs.coeff_apply] at ha
    rw [ha, hb]
    rw [show (1 - t) * 1 + t * 1 = (1 : ℝ) by ring]

end MMP.Flips
