module

public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Divisorially log terminal pairs

A log pair `(X, Δ)` whose boundary `Δ` has all coefficients in `[0, 1]` is *divisorially log
terminal* (*dlt*) if there is a closed subset `Z ⊆ X` such that `X ∖ Z` with the restriction of
`Δ` is a log smooth pair and every divisor over `X` whose center lies in `Z` has positive log
discrepancy with respect to `(X, Δ)`.

## Main definitions

* `BCHM.IsDivisoriallyLogTerminal`: `(X, Δ)` is a dlt pair.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k`, for an arbitrary field
`k`; Birkar, Cascini, Hacon and McKernan work over `k = ℂ`.

The closed subset `Z` is a `TopologicalSpace.Closeds X`; its complement is the open subscheme
`Z.compl`, a `k`-scheme through `Z.compl.ι ≫ sX`, and the restriction of `Δ` to it is
`Mori.DivisorWithCoeffs.restrictOpen`, which keeps the coefficients of the prime divisors meeting
`X ∖ Z`. Log smoothness of the restricted pair is `BCHM.IsLogSmooth`; since a log pair lives on a
variety, this forces `X ∖ Z` to be nonempty, which costs nothing when the smooth locus of `X` is
dense, as it is over `ℂ`.

A divisor over `X` is `Flips.ProperDivisorOver` (a proper birational morphism `f : Y ⟶ X` from a
normal variety and a prime divisor `F` of `Y`) and its center is `Flips.ProperDivisorOver.center`.
The log discrepancy `Flips.IsLogDiscrepancy` is a predicate on its value, computed with a
canonical divisor `K` of dimension `n`; the positivity condition quantifies over every `n`, every
`K` and every value it allows. It is vacuous unless `K` is a canonical divisor of `X` with `K + Δ`
`ℝ`-Cartier, and the log discrepancy does not depend on these choices.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log pair `(X, Δ)` with `Δ` a boundary is *divisorially log terminal* (*dlt*) if there is a
closed subset `Z ⊆ X` such that `X ∖ Z` with the restriction of `Δ` is a log smooth pair and
every divisor over `X` whose center lies in `Z` has positive log discrepancy with respect to
`(X, Δ)`. -/
@[mmp "def_voc_dlt"]
public structure IsDivisoriallyLogTerminal (Δ : RDivisor X) : Prop extends IsLogPair sX Δ where
  /-- The coefficients of `Δ` lie in `[0, 1]`. -/
  isBoundary : IsBoundary Δ
  /-- There is a closed `Z ⊆ X` such that `X ∖ Z` with the restriction of `Δ` is a log smooth
  pair and every divisor over `X` with center in `Z` has positive log discrepancy with respect to
  `(X, Δ)`. -/
  exists_closeds : ∃ Z : Closeds X,
    IsLogSmooth (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX)
      (DivisorWithCoeffs.restrictOpen (Z.compl : X.Opens) Δ) ∧
      ∀ (n : ℕ) (K : Divisor X) (E : ProperDivisorOver k sX), (E.center : Set X) ⊆ Z →
        ∀ b : ℝ, IsLogDiscrepancy sX n K Δ E.valuation b → 0 < b

end MMP.BCHM
