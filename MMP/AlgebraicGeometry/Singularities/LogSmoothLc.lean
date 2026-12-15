module
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothLogDiscrepancyZero
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Log smooth pairs with boundary coefficients are log canonical

A log smooth log pair over a perfect field whose divisor is a boundary, that is, has every
coefficient in the closed unit interval, is log canonical: every divisor over the underlying
variety with nonempty centre on it has nonnegative log discrepancy with respect to the pair.

## Main results

* `BCHM.IsLogSmooth.isLogCanonical`: a log smooth log pair whose divisor is a boundary is log
  canonical.

## Implementation notes

Log canonicity is stated relative to a chosen canonical divisor of the variety, and the theorem
holds for every such choice. As the variety is smooth, every real divisor on it is
$\mathbb{R}$-Cartier, so no Cartier hypothesis on the log canonical divisor is needed. The base
field is an arbitrary perfect field rather than the complex numbers.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log smooth log pair `(X, Δ)` with `Δ` a boundary is log canonical, with respect to every
canonical divisor `K` of `X` of dimension `n`. -/
@[mmp "lem_bnv_log_smooth_lc"]
public theorem IsLogSmooth.isLogCanonical [PerfectField k] {Δ : RDivisor X}
    (h : IsLogSmooth sX Δ) (hΔ : MMP.Flips.IsBoundary Δ) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    MMP.Flips.IsLogCanonical sX n K Δ := by
  have hcart : ∀ D : Divisor X, D.IsCartier := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => exact Divisor.isCartier_zero
    | add f g hf hg => exact hf.add hg
    | single E m =>
      have := (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme h.isSmoothScheme E).zsmul m
      simpa [Finsupp.smul_single] using this
  refine (MMP.Flips.isLogCanonical_iff_logDiscrepancy sX n K Δ).2
    ⟨⟨h.isLogPair.isNormalVariety, hΔ⟩, hK,
      Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart _, ?_⟩
  intro F _ b hb
  by_contra hneg
  have := h.isLogDiscrepancy_eq_zero_of_nonpos hΔ hb (not_le.1 hneg).le
  linarith

end MMP.BCHM
