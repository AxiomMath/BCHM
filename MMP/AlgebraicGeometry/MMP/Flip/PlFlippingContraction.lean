module

public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# pl-flipping contractions

Let `(X, Δ)` be a purely log terminal pair and `f : X ⟶ Z` a projective morphism of normal
varieties. Then `f` is a *pl-flipping contraction* if `X` is `ℚ`-factorial, `f` is a small
birational contraction with relative Picard number `ρ(X/Z) = 1`, `-(K_X + Δ)` is `f`-ample, the
reduced part `S = ⌊Δ⌋` is a prime divisor, and `-S` is `f`-ample.

## Main definitions

* `BCHM.IsPlFlippingContraction`: `f : X ⟶ Z` is a pl-flipping contraction of `(X, Δ)`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sZ : Z ⟶ Spec k`, for
an arbitrary field `k`; [BCHM] works over `k = ℂ`. That `f` is a morphism over `k` is part of
`Flips.IsSmall` (through `Flips.IsContraction`), and so is properness of `f`.

[BCHM] fixes a canonical divisor `K_X`; here `-(K + Δ)` is asked to be `f`-ample for some canonical
divisor `K` of `X`. Over `ℂ` the canonical divisors are linearly equivalent, and `f`-ampleness of
an `ℝ`-divisor is invariant under adding a principal divisor `(φ)`: if `A = ∑ r_j A_j` with `A_j`
`f`-ample Cartier and `r_j > 0`, choose `N` with `1/N < r_1`; then
`A - (φ) = (r_1 - 1/N) A_1 + (1/N)(A_1 - N (φ)) + ∑_{j ≥ 2} r_j A_j`. So the two readings agree.

That `S = ⌊Δ⌋` is a prime divisor means `⌊Δ⌋ = 1 · S` for a prime divisor `S` of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.9.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- A projective morphism `f : X ⟶ Z` of normal varieties is a *pl-flipping contraction* of the
purely log terminal pair `(X, Δ)` if `X` is `ℚ`-factorial, `f` is a small birational contraction
with `ρ(X/Z) = 1`, `-(K_X + Δ)` is `f`-ample, `S = ⌊Δ⌋` is a prime divisor and `-S` is
`f`-ample. -/
@[mmp "def_voc_pl_flipping_contraction"]
public structure IsPlFlippingContraction (Δ : RDivisor X) (f : X ⟶ Z) : Prop where
  /-- The pair `(X, Δ)` is purely log terminal. -/
  isPurelyLogTerminal : IsPurelyLogTerminal sX Δ
  /-- `Z` is a normal variety over `k`. -/
  isNormalVariety_target : IsNormalVariety k sZ
  /-- `f` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective f
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : MMP.Fourfold.IsQFactorial sX
  /-- `f` is a small birational contraction over `k`. -/
  isSmall : IsSmall k sZ sX f
  /-- The relative Picard number `ρ(X/Z)` is one. -/
  relativePicardNumber_eq_one : Flips.relativePicardNumber sX f = 1
  /-- `-(K_X + Δ)` is `f`-ample for a canonical divisor `K_X` of `X`. -/
  exists_isRelativelyAntiAmple : ∃ (n : ℕ) (K : Divisor X), K.IsCanonicalDivisor sX n ∧
    IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ)
  /-- The reduced part `S = ⌊Δ⌋` is a prime divisor. -/
  exists_reducedPart_eq_single : ∃ S : Mori.PrimeDivisor X, reducedPart Δ = Finsupp.single S 1
  /-- `-S` is `f`-ample, for `S = ⌊Δ⌋`. -/
  isRelativelyAntiAmple_reducedPart : IsRelativelyAntiAmple f (Divisor.toRDivisor (reducedPart Δ))

end MMP.BCHM
