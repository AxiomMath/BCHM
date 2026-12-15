module
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlace

/-!
# Components through the centre of a log canonical place of a log smooth pair

Let `(X, Θ)` be a log smooth log pair whose coefficients are at most one, and let `F` be a divisor
over `X` with log discrepancy `a_ℓ(F, X, Θ) ≤ 0`, with centre `W` on `X`. Then every prime
component of `Supp Θ` containing `W` has coefficient one in `Θ`.

## Main results

* `IsLogSmooth.coeff_eq_one_of_isLogDiscrepancy_nonpos`: on a log smooth pair, the components of
  `Supp Θ` through the centre of a divisor of non-positive log discrepancy have coefficient one.

## Implementation notes

The divisor `F` over `X` is a `Flips.ProperDivisorOver`, with centre `F.center`; the log
discrepancy is `Flips.IsLogDiscrepancy`, with respect to a divisor `K` of dimension `d`. In [BCHM]
`Θ` is a boundary; only the upper bound `Θ.coeff P ≤ 1` on the coefficients is used. A prime
component of `Supp Θ` is a prime divisor `P` with `Θ.coeff P ≠ 0`. [BCHM] works over `ℂ`; here `k`
is any perfect field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Components through a log canonical place of a log smooth pair.** Let `(X, Θ)` be a log
smooth log pair over a perfect field whose coefficients are at most one, and let `F` be a divisor
over `X` with log discrepancy `a_ℓ(F, X, Θ) ≤ 0`. Then every prime component `P` of `Supp Θ`
containing the centre of `F` has coefficient one in `Θ`. -/
@[mmp "lem_bcv_log_smooth_centre_coefficients"]
public theorem IsLogSmooth.coeff_eq_one_of_isLogDiscrepancy_nonpos {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Θ : RDivisor X} (hΘ : IsLogSmooth sX Θ) (hΘ1 : ∀ P, Θ.coeff P ≤ 1)
    (F : ProperDivisorOver k sX) {d : ℕ} {K : Divisor X} {b : ℝ}
    (hb : IsLogDiscrepancy sX d K Θ F.valuation b) (hb0 : b ≤ 0)
    {P : Mori.PrimeDivisor X} (hP : Θ.coeff P ≠ 0) (hWP : (F.center : Set X) ⊆ P.support) :
    Θ.coeff P = 1 := by
  classical
  have hY : IsNormalVariety k sX := hΘ.isLogPair.isNormalVariety
  have hmem : ∀ Q : Mori.PrimeDivisor X, Θ.coeff Q ≠ 0 →
      Q ∈ (MMP.Intersection.reducedDivisor Θ).support := fun Q hQ => by
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
      MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf, if_pos]
    · exact one_ne_zero
    · rw [Finsupp.mem_support_iff]
      exact hQ
  exact MMP.Flips.coeff_eq_one_of_isLogDiscrepancy_nonpos sX hY.1 hΘ.isSmoothScheme
    hΘ.isSNCDivisor hmem (fun Q _ => hΘ1 Q) F hb hb0 (hmem P hP) hWP

end MMP.BCHM
