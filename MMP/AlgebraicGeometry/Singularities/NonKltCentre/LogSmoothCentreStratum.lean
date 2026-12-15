module
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlaceStratum

/-!
# Centres of divisors of non-positive log discrepancy on a log smooth pair

Let `k` be a perfect field and `(X, Θ)` a log smooth pair over `k` such that every coefficient of
`Θ` is at most `1`, and let `ν` be a divisor over `X` whose log discrepancy with respect to
`(X, Θ)` is non-positive. Then the centre of `ν` on `X` is an irreducible component of the
intersection of the components of `Θ` which contain the centre of `ν`.

## Main results

* `IsLogSmooth.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos`: for a log smooth pair
  `(X, Θ)` with coefficients at most `1` and a divisor `ν` over `X` of non-positive log
  discrepancy, the centre of `ν` is maximal among the irreducible subsets of the intersection of
  the components of `Θ` containing the centre of `ν`.

## Implementation notes

The scheme `X` lies over `k` through the structure morphism `sX : X ⟶ Spec k`, and `Θ` is a
`Mori.RDivisor X`. The divisor `ν` over `X` is a `Flips.ProperDivisorOver k sX`, with centre
`ν.center`. The components of `Θ` are the prime divisors `P` with `Θ.coeff P ≠ 0`, and `P`
contains `ν.center` when `ν.center ⊆ P.support`. A log discrepancy of `ν` is a real number `b` with
`Flips.IsLogDiscrepancy sX n K Θ ν.valuation b`, for `n` the dimension of `X` and `K` a canonical
divisor of `X`, and it is non-positive when `b ≤ 0`. Since `IsLogSmooth` includes effectivity of
`Θ`, every coefficient of `Θ` lies in `[0, 1]` exactly when `Θ.coeff P ≤ 1` for every prime divisor
`P`. An irreducible component of a subset `C` of `X` is a maximal irreducible subset of `C`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- Let `(X, Θ)` be a log smooth log pair with `Θ.coeff P ≤ 1` for every prime divisor `P`, and `ν`
a divisor over `X` with a log discrepancy `b ≤ 0` with respect to `(X, Θ)`. Then `ν.center` is an
irreducible component of the intersection of the supports of the prime divisors `P` with
`Θ.coeff P ≠ 0` and `ν.center ⊆ P.support`. -/
@[mmp "lem_bcv_log_smooth_centre_stratum"]
public theorem IsLogSmooth.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Θ : RDivisor X} (hΘ : IsLogSmooth sX Θ) (hΘ1 : ∀ P, Θ.coeff P ≤ 1)
    (ν : MMP.Flips.ProperDivisorOver k sX) {n : ℕ} {K : Divisor X} {b : ℝ}
    (hb : MMP.Flips.IsLogDiscrepancy sX n K Θ ν.valuation b) (hb0 : b ≤ 0) :
    Maximal (fun T : Set X => IsIrreducible T ∧
        T ⊆ ⋂ P ∈ {P : Mori.PrimeDivisor X | Θ.coeff P ≠ 0 ∧ (ν.center : Set X) ⊆ P.support},
          (P.support : Set X))
      (ν.center : Set X) := by
  classical
  have hmem : ∀ P : Mori.PrimeDivisor X,
      P ∈ (MMP.Intersection.reducedDivisor Θ).support ↔ Θ.coeff P ≠ 0 := by
    intro P
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.support_reducedDivisorOf, Finsupp.mem_support_iff,
      DivisorWithCoeffs.coeff_apply]
  have key := MMP.Flips.maximal_center_subset_iInter_of_logDiscrepancy_nonpos sX
    hΘ.isLogPair.isNormalVariety.1 hΘ.isSmoothScheme hΘ.isSNCDivisor
    (fun P hP => (hmem P).2 hP) (fun P hP => hΘ1 P) ν hb hb0
  have hset : {P : Mori.PrimeDivisor X | P ∈ (MMP.Intersection.reducedDivisor Θ).support ∧
      (ν.center : Set X) ⊆ P.support} =
      {P : Mori.PrimeDivisor X | Θ.coeff P ≠ 0 ∧ (ν.center : Set X) ⊆ P.support} := by
    ext P
    simp only [Set.mem_setOf_eq, hmem]
  rw [hset] at key
  exact key

end MMP.BCHM
