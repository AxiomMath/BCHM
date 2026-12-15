module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective

/-!
# Restrictions of effective divisors are effective

Let `Z` be a `ℚ`-factorial normal variety, `P` a prime divisor of `Z`, and `j : T ⟶ Z` a closed
immersion of an integral normal scheme `T` with image `P`. If `G ≥ 0` is an `ℝ`-divisor on `Z`
whose coefficient along `P` is zero, then every restriction of `G` to `T` along `j`, in the sense
of `RDivisor.IsRestriction`, is effective.

## Main results

* `RDivisor.IsRestriction.nonneg`: on a `ℚ`-factorial normal variety, every restriction of an
  effective `ℝ`-divisor to a normal prime divisor is effective.

## Implementation notes

The vanishing of the coefficient of `G` along `P` is not a separate hypothesis: a restriction of
`G` along `j` presents `G` as a real combination of Cartier divisors with coefficient zero along
`P`, so its existence already forces that coefficient to vanish. That `Z` is integral and
quasi-compact is part of `ℚ`-factoriality (`Fourfold.IsQFactorial`).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- Let `Z` be a `ℚ`-factorial normal variety, `P` a prime divisor of `Z`, and `j : T ⟶ Z` a closed
immersion of an integral normal scheme with image `P`. If `G ≥ 0` is an `ℝ`-divisor on `Z` and `G'`
is a restriction of `G` to `T` along `j` (`RDivisor.IsRestriction`), then `G' ≥ 0`. -/
@[mmp "lem_bnv_restriction_effective"]
public theorem RDivisor.IsRestriction.nonneg {k : Type u} [Field k] {Z T : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of k)}
    (hZ : Fourfold.IsQFactorial sZ) [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {j : T ⟶ Z} [IsClosedImmersion j] {P : PrimeDivisor Z}
    (hP : Set.range j.base = (P.support : Set Z)) {G : RDivisor Z} (hG : 0 ≤ G)
    {G' : RDivisor T} (hG' : G.IsRestriction j P G') : 0 ≤ G' := by
  classical
  have hZv : AlgebraicGeometry.IsVariety k sZ := hZ.1.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  have hGP : G.coeff P = 0 := by
    obtain ⟨m, r, L, L', -, hL0, hD, -, -⟩ := hG'
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hL0 i]
    simp
  have hcart : ∀ Q ∈ G.support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor Z)) :=
    fun Q _ => hZ.2 _
  exact ((RDivisor.isCartierCombination_and_isRestriction_nonneg j P hP G hG hGP hcart).2
    G' hG').1
