module
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs

/-!
# Linearity of the restriction of `ℝ`-divisors to a prime divisor

Let `X` and `S` be locally noetherian normal schemes, `j : S ⟶ X` a morphism, `P` a prime
divisor of `X`, `D` and `D'` two `ℝ`-divisors on `X`, and `G` and `G'` two `ℝ`-divisors on `S`.
If `G` is a restriction of `D` to `P` along `j`, in the sense of `RDivisor.IsRestriction`, and
`G'` is a restriction of `D'` to `P` along `j`, then for all real numbers `a` and `a'` the divisor
`a • G + a' • G'` is a restriction of `a • D + a' • D'` to `P` along `j`.

## Main results

* `RDivisor.IsRestriction.smul_add_smul`: if `G` is a restriction of `D` and `G'` a restriction
  of `D'`, then `a • G + a' • G'` is a restriction of `a • D + a' • D'`.

## Implementation notes

Linearity is stated for the predicate `RDivisor.IsRestriction`, not for a restriction function,
and `RDivisor.IsRestriction.smul_add_smul` assumes nothing of `X` and `S` beyond local
noetherianity and normality. When `X` is noetherian and integral, `j` is a closed immersion of an
integral scheme with image the support of `P`, and `D` and `D'` are `ℝ`-Cartier with
`D.coeff P = 0` and `D'.coeff P = 0`, restrictions are unique by
`RDivisor.existsUnique_isRestriction`, so `a • G + a' • G'` is then the restriction of
`a • D + a' • D'` to `P` along `j`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S]
  [IsNormal S]

/-- The restriction of `ℝ`-divisors to a prime divisor is linear: if `G` is a restriction of `D`
and `G'` is a restriction of `D'` to `P` along `j`, then `a • G + a' • G'` is a restriction of
`a • D + a' • D'`. -/
@[mmp "lem_bpr_restriction_unique"]
public theorem RDivisor.IsRestriction.smul_add_smul {j : S ⟶ X} {P : PrimeDivisor X}
    {D D' : RDivisor X} {G G' : RDivisor S} (hG : D.IsRestriction j P G)
    (hG' : D'.IsRestriction j P G') (a a' : ℝ) :
    (a • D + a' • D').IsRestriction j P (a • G + a' • G') := by
  obtain ⟨m, r, L, L', hC, h0, hD, hP, hGe⟩ := hG
  obtain ⟨m', r', K, K', hC', h0', hD', hP', hGe'⟩ := hG'
  refine ⟨m + m', Fin.append (fun i => a * r i) (fun k => a' * r' k), Fin.append L K,
    Fin.append L' K', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simpa using hC i
    · simpa using hC' k
  · intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simpa using h0 i
    · simpa using h0' k
  · rw [Fin.sum_univ_add, hD, hD', Finset.smul_sum, Finset.smul_sum]
    simp [smul_smul]
  · intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simpa using hP i
    · simpa using hP' k
  · rw [Fin.sum_univ_add, hGe, hGe', Finset.smul_sum, Finset.smul_sum]
    simp [smul_smul]

end MMP.Mori
