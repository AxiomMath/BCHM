module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Divisorial contractions of log canonical pairs

Let `(X, Δ)` be a log canonical log pair and `f : X ⟶ Z` a projective morphism of normal
varieties. Then `f` is a *divisorial contraction* of `(X, Δ)` if `X` is `ℚ`-factorial, `f` is a
birational contraction with relative Picard number `ρ(X/Z) = 1` whose exceptional set `Ex(f)` is
a prime divisor of `X`, and `-(K_X + Δ)` is `f`-ample.

## Main definitions

* `BCHM.IsDivisorialContractionOfPair`: `f` is a divisorial contraction of `(X, Δ)`.

## Implementation notes

The canonical divisor `K_X` is an explicit argument `K`, together with the dimension `n` of `X` for
which it is canonical (`Mori.Divisor.IsCanonicalDivisor`), as in `Flips.IsLogCanonical`; [BCHM]
fixes one canonical divisor `K_X`.

That `(X, Δ)` is a log canonical log pair is `Flips.IsLogCanonical sX n K Δ`: `X` is a normal
variety, `Δ` is a boundary (so in particular effective, as in `BCHM.IsLogPair`), `K` is a canonical
divisor, `K + Δ` is `ℝ`-Cartier, and every discrepancy `a(F, X, Δ)` of a divisor `F` with nonempty
centre on `X` is `≥ -1`. The bound `coeff_P Δ ≤ 1` is part of the notion in [BCHM] too, being the
discrepancy condition at the prime divisors `P` of `X`.

The exceptional set is `Flips.exceptionalSet f`, the set of points of `X` near which `f` is not an
open immersion, and "`Ex(f)` is a prime divisor" says it is the support of a prime divisor `E` of
`X`. The relative Picard number is `Flips.relativePicardNumber`, the `f`-ampleness of `-(K_X + Δ)`
is `Flips.IsRelativelyAntiAmple f (K_X + Δ)`, and a projective morphism is
`IsGrothendieckProjective`.

The name differs from `Mori.IsDivisorialContraction`, the divisorial contraction of an
extremal ray of `NE(X)` in the sense of Kollár–Mori, which involves no pair.

The base field is an arbitrary field `k`; [BCHM] works over `k = ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.9.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- Let `(X, Δ)` be a log canonical log pair, with canonical divisor `K` of `X` (of dimension
`n`), and `f : X ⟶ Z` a projective morphism to a normal variety `Z`. Then `f` is a *divisorial
contraction* of `(X, Δ)` if `X` is `ℚ`-factorial, `f` is a birational contraction with
`ρ(X/Z) = 1` whose exceptional set `Ex(f)` is a prime divisor of `X`, and `-(K + Δ)` is
`f`-ample. -/
@[mmp "def_voc_divisorial_contraction"]
public structure IsDivisorialContractionOfPair (n : ℕ) (K : Divisor X) (Δ : RDivisor X)
    (f : X ⟶ Z) : Prop where
  /-- `(X, Δ)` is a log canonical log pair, `K` being a canonical divisor of `X`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX n K Δ
  /-- `Z` is a normal variety. -/
  isNormalVariety_target : IsNormalVariety k sZ
  /-- `f` is projective. -/
  isGrothendieckProjective : MMP.IsGrothendieckProjective f
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : MMP.Fourfold.IsQFactorial sX
  /-- `f` is a birational contraction. -/
  isBirationalContraction : MMP.Flips.IsBirationalContraction k sZ sX f
  /-- `ρ(X/Z) = 1`. -/
  relativePicardNumber_eq_one : MMP.Flips.relativePicardNumber sX f = 1
  /-- The exceptional set `Ex(f)` is a prime divisor of `X`. -/
  exists_exceptionalSet_eq : ∃ E : MMP.Mori.PrimeDivisor X, MMP.Flips.exceptionalSet f = E.support
  /-- `-(K + Δ)` is `f`-ample. -/
  isRelativelyAntiAmple : MMP.Flips.IsRelativelyAntiAmple f (MMP.Flips.logCanonicalDivisor K Δ)

end MMP.BCHM
