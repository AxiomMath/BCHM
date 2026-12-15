module
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic

/-!
# A rational adjoint divisor which is `ℝ`-Cartier is `ℚ`-Cartier

Let `X` be a normal scheme, `K` a divisor on `X` and `E` a `ℚ`-divisor on `X`. If `K + E`,
regarded as an `ℝ`-divisor, is an `ℝ`-linear combination of Cartier divisors, then the
`ℚ`-divisor `K + E` is `ℚ`-Cartier: some nonzero integral multiple of it is an integral Cartier
divisor. The condition `K + E = ∑ rⱼ Lⱼ` is a linear system with rational coefficients in the
unknowns `rⱼ`; it has a real solution, hence a rational one.

## Main results

* `Flips.QDivisor.isQCartier_toQDivisor_add_of_isCartierCombination`: if `K + E` is `ℝ`-Cartier
  then `K + E` is `ℚ`-Cartier.

## Implementation notes

In [BCHM] `X` is a normal variety and `K = K_X` is a canonical divisor. Neither is used: the
statement holds for any divisor `K` on a locally noetherian normal scheme, and is stated so.
`ℝ`-Cartier is `Flips.IsCartierCombination` over `ℝ`; `ℚ`-Cartier is `Mori.QDivisor.IsQCartier`,
which is equivalent to `Flips.IsCartierCombination` over `ℚ` by
`Mori.QDivisor.isCartierCombination_iff_isQCartier`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- Let `K` be a divisor and `E` a `ℚ`-divisor on a normal scheme `X`. If `K + E` is `ℝ`-Cartier,
then `K + E` is `ℚ`-Cartier. -/
@[mmp "lem_bcv_rational_adjoint_q_cartier"]
public theorem QDivisor.isQCartier_toQDivisor_add_of_isCartierCombination {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (K : Divisor X) (E : QDivisor X)
    (h : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor E)) :
    (Divisor.toQDivisor K + E).IsQCartier := by
  refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
  rw [map_add, QDivisor.toRDivisor_toQDivisor]
  exact h

end MMP.Flips
