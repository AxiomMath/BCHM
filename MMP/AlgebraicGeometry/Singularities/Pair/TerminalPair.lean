module

public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Terminal pairs

A log pair `(X, Δ)` is *terminal* if `a_ℓ(F, X, Δ) > 1` for every divisor `(Y, f, F)` over `X`
which is exceptional over `X`, that is, whose centre on `X` has codimension at least two.

## Main definitions

* `BCHM.IsTerminalPair`: the log pair `(X, Δ)` is terminal.

## Implementation notes

A divisor over `X` is `Flips.ProperDivisorOver` (a prime divisor on a normal variety mapping
properly and birationally onto `X`), exceptionality is `Flips.ProperDivisorOver.IsExceptional`
(`dim Center_X(F) ≤ dim X - 2`), and the log discrepancy `a_ℓ(F, X, Δ) = 1 + a(F, X, Δ)` is the
predicate `Flips.IsLogDiscrepancy` on its value, computed with a canonical divisor `K_X` of `X` of
dimension `n`. The inequality is required of every value obtained from every such choice of `n`
and `K_X`; the value does not depend on the choice.

The base field is an arbitrary field `k`; [KollarMori] and [BCHM] work over `k = ℂ`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Definition 2.34
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log pair `(X, Δ)` is *terminal* if `a_ℓ(F, X, Δ) > 1` for every divisor `(Y, f, F)` over
`X` which is exceptional over `X`. -/
@[mmp "def_voc_terminal"]
public structure IsTerminalPair (Δ : RDivisor X) : Prop extends IsLogPair sX Δ where
  /-- Every exceptional divisor over `X` has log discrepancy `> 1`, for every canonical divisor
  `K_X` (of dimension `n`) used to compute it. -/
  one_lt_logDiscrepancy :
    ∀ (n : ℕ) (K : Divisor X) (E : MMP.Flips.ProperDivisorOver k sX), E.IsExceptional →
      ∀ b : ℝ, MMP.Flips.IsLogDiscrepancy sX n K Δ E.valuation b → 1 < b

end MMP.BCHM
