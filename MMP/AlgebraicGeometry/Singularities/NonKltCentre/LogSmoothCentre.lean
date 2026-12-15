module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlace
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlaceComponent

/-!
# Centers of non-positive log discrepancy on a log smooth pair

Let `(X, Θ)` be a log smooth log pair whose boundary `Θ` has coefficients at most one, and let `F`
be a divisor over `X` with log discrepancy `a_ℓ(F, X, Θ) ≤ 0`. Then the center
`W = Center_X(F)` lies in a prime component of `Supp Θ` whose coefficient in `Θ` is `1`.

## Main results

* `BCHM.IsLogSmooth.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos`: a component of `Θ` with
  coefficient `1` contains the center of a divisor of non-positive log discrepancy.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k` over a perfect field
`k`, generalising the case `k = ℂ` treated in [BCHM]. A divisor over `X` is
`Flips.ProperDivisorOver`, its center is `Flips.ProperDivisorOver.center`, and the log discrepancy
is the predicate `Flips.IsLogDiscrepancy` on its value, computed with a canonical divisor `K` of
dimension `n`. Of the boundary condition `0 ≤ Θ ≤ 1` only the upper bound is assumed, effectivity
being part of the log pair.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- On a log smooth log pair `(X, Θ)` with `Θ ≤ 1`, the center of a divisor `F` over `X` with
log discrepancy `a_ℓ(F, X, Θ) ≤ 0` is contained in a prime divisor `P` with coefficient `1`
in `Θ`. -/
@[mmp "lem_bcv_log_smooth_centre"]
public theorem IsLogSmooth.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos [PerfectField k]
    {Θ : RDivisor X} (hΘ : IsLogSmooth sX Θ) (hΘ1 : ∀ P, Θ.coeff P ≤ 1)
    (ν : ProperDivisorOver k sX) {n : ℕ} {K : Divisor X} {b : ℝ}
    (hb : IsLogDiscrepancy sX n K Θ ν.valuation b) (hb0 : b ≤ 0) :
    ∃ P : Mori.PrimeDivisor X, Θ.coeff P = 1 ∧ (ν.center : Set X) ⊆ P.support := by
  classical
  have hY : IsNormalVariety k sX := hΘ.isLogPair.isNormalVariety
  have hBS : ∀ P, Θ.coeff P ≠ 0 → P ∈ (MMP.Intersection.reducedDivisor Θ).support :=
    fun P hP => by
      rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
        MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf, if_pos]
      · exact one_ne_zero
      · rw [Finsupp.mem_support_iff]
        exact hP
  have hB1 : ∀ P ∈ (MMP.Intersection.reducedDivisor Θ).support, Θ.coeff P ≤ 1 :=
    fun P _ => hΘ1 P
  obtain ⟨P, hP, hPc⟩ := exists_mem_support_center_subset_of_isLogDiscrepancy_lt_one sX hY.1
    hΘ.isSmoothScheme hΘ.isSNCDivisor hBS ν hb (by linarith)
  exact ⟨P, coeff_eq_one_of_isLogDiscrepancy_nonpos sX hY.1 hΘ.isSmoothScheme hΘ.isSNCDivisor
    hBS hB1 ν hb hb0 hP hPc, hPc⟩

end MMP.BCHM
