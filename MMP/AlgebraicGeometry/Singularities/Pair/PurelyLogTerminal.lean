module

public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Purely log terminal pairs

A log pair `(X, Δ)` whose boundary `Δ` has all coefficients in `[0, 1]` is *purely log terminal*
(*plt*) if every divisor `F` over `X` that is exceptional over `X`, that is, whose center on `X`
has codimension at least two, has positive log discrepancy with respect to `(X, Δ)`; the log
discrepancy of `F` is one plus the discrepancy of `F` with respect to `(X, Δ)`.

## Main definitions

* `IsPurelyLogTerminal`: `(X, Δ)` is a plt pair.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k`, for an arbitrary field
`k`, whereas Birkar, Cascini, Hacon and McKernan work over `k = ℂ`.

A divisor over `X` is `ProperDivisorOver` (a proper birational morphism `f : Y ⟶ X` from a normal
variety and a prime divisor `F` of `Y`), exceptional when `ProperDivisorOver.IsExceptional`; a
boundary is `IsBoundary`. The log discrepancy `IsLogDiscrepancy` is a predicate on its value,
computed with a canonical divisor `K` of dimension `n`; the positivity condition quantifies over
every `n`, every `K` and every value `b` that the predicate allows for the valuation of `F`. That
predicate is vacuous unless `K` is a canonical divisor of `X` with `K + Δ` `ℝ`-Cartier, and the
value `b` does not depend on the choice of `n` and `K`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log pair `(X, Δ)` with `Δ` a boundary is *purely log terminal* (*plt*) if every divisor over
`X` which is exceptional over `X` has positive log discrepancy with respect to `(X, Δ)`. -/
@[mmp "def_voc_plt"]
public structure IsPurelyLogTerminal (Δ : RDivisor X) : Prop extends IsLogPair sX Δ where
  /-- The coefficients of `Δ` lie in `[0, 1]`. -/
  isBoundary : IsBoundary Δ
  /-- Every exceptional divisor over `X` has positive log discrepancy with respect to `(X, Δ)`. -/
  logDiscrepancy_pos : ∀ (n : ℕ) (K : Divisor X) (E : ProperDivisorOver k sX), E.IsExceptional →
    ∀ b : ℝ, IsLogDiscrepancy sX n K Δ E.valuation b → 0 < b

end MMP.BCHM
