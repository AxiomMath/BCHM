module
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# The sup norm of a divisor

The *sup norm* of a divisor with coefficients in a seminormed additive group, such as an
`ℝ`-divisor, is the largest norm of one of its coefficients, the maximum taken over the finitely
many prime divisors in its support; the sup norm of the zero divisor is `0`.

## Main definitions

* `DivisorWithCoeffs.supNorm`: the sup norm of a divisor with coefficients in a seminormed
  additive group.

## Implementation notes

The norm is defined for divisors with coefficients in any seminormed additive group, not only for
`ℝ`-divisors; for real coefficients the norm of a coefficient is its absolute value
(`Real.norm_eq_abs`). The maximum is computed as a `Finset.sup` in `ℝ≥0` over the support, so the
maximum over the empty support is `0`.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, §3.1.
-/

open scoped NNReal

namespace MMP.Mori.DivisorWithCoeffs

universe u

variable {R : Type*} [SeminormedAddGroup R] {X : AlgebraicGeometry.Scheme.{u}}

/-- The *sup norm* of a divisor `D` with coefficients in a seminormed additive group: the maximum
of the norms `‖D.coeff P‖` over the finitely many prime divisors `P` in `D.support`, and `0` for
the zero divisor. For an `ℝ`-divisor this is the maximum of the absolute values `|D.coeff P|`. -/
@[expose, mmp "def_bpr_sup_norm"]
public noncomputable def supNorm (D : DivisorWithCoeffs R X) : ℝ :=
  ((D.support.sup fun P => ‖D.coeff P‖₊ : ℝ≥0) : ℝ)

end MMP.Mori.DivisorWithCoeffs
