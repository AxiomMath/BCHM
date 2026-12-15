module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Non-klt centres of a log pair

Let `(X, Δ)` be a log pair in the sense of `BCHM.IsLogPair`. A *non-klt centre* of `(X, Δ)` is a
closed subset of `X` of the form `Center_X(F) = f(F)` for a divisor `(Y, f, F)` over `X` (with `f`
proper and birational) whose log discrepancy satisfies `a_ℓ(F, X, Δ) ≤ 0`.

## Main definitions

* `BCHM.IsNonKltCentre`: `Z` is a non-klt centre of the log pair `(X, Δ)`.

## Implementation notes

A divisor over `X` is `Flips.ProperDivisorOver`, its centre is `Flips.ProperDivisorOver.center`,
and the log discrepancy `a_ℓ(F, X, Δ) = 1 + a(F, X, Δ)` is the predicate `Flips.IsLogDiscrepancy`
on its value, computed with a canonical divisor `K_X` of dimension `n` with `K_X + Δ` `ℝ`-Cartier.
The canonical divisor, the dimension and the value enter existentially, which is harmless: the log
discrepancy does not depend on the choice of `K_X`, since two canonical divisors `div(ω)` and
`div(gω)` change both terms of `a(F, X, Δ)` by `ord_F(g)`. The base field is an arbitrary field
`k`, whereas [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A closed subset `Z ⊆ X` is a *non-klt centre* of the log pair `(X, Δ)` if `Z = Center_X(F)`
for a divisor `(Y, f, F)` over `X` with log discrepancy `a_ℓ(F, X, Δ) ≤ 0`, the log discrepancy
being computed with a canonical divisor `K_X` with `K_X + Δ` `ℝ`-Cartier. -/
@[expose, mmp "def_voc_non_klt_centre"]
public def IsNonKltCentre (Δ : RDivisor X) (Z : Set X) : Prop :=
  IsLogPair sX Δ ∧
    ∃ (F : MMP.Flips.ProperDivisorOver k sX) (n : ℕ) (K : Divisor X) (b : ℝ),
      (F.center : Set X) = Z ∧ MMP.Flips.IsLogDiscrepancy sX n K Δ F.valuation b ∧ b ≤ 0

end MMP.BCHM
