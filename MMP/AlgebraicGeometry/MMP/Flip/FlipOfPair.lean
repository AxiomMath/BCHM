module

public import MMP.AlgebraicGeometry.MMP.Flip.FlippingContraction

/-!
# Flips of flipping contractions

Let `f : X ⟶ Z` be a flipping contraction of an lc log pair `(X, Δ)` with canonical divisor `K`.
A *flip* of `f` is a pair `(fp, g)` of a projective morphism `fp : X' ⟶ Z` from a normal variety
`X'` and a rational map `g : X ⤏ X'` which is a `(K + Δ)`-flip of `f` in the sense of
`Flips.IsFlip`: `g` is a modification of `f` into `fp` which is a morphism in codimension one, `fp`
is a small birational contraction, and the pushforward
`Mori.RationalMap.transformDivisor g (K + Δ)` is `ℝ`-Cartier and `fp`-ample.

## Main definitions

* `IsFlipOfPair`: `(fp, g)` is a flip of the flipping contraction `f` of `(X, Δ)`.

## Implementation notes

As in `IsFlippingContraction`, the canonical divisor `K` of `X` (of dimension `n`) is an
explicit argument, and the flip is a `(K + Δ)`-flip for this `K`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.9.1
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.26.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X Z X' : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) (sX' : X' ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian X'] [IsNormal X']
  [CompactSpace X']

/-- A pair `(fp, g)` of a morphism `fp : X' ⟶ Z` and a rational map `g : X ⤏ X'` is a *flip* of
the flipping contraction `f : X ⟶ Z` of the lc log pair `(X, Δ)`, with canonical divisor `K` of
`X` of dimension `n`, if `fp` is projective, `X'` is a normal variety, and `g` is a `(K + Δ)`-flip
of `f` in the sense of `Flips.IsFlip`. -/
@[mmp "def_voc_flip"]
public structure IsFlipOfPair (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (f : X ⟶ Z)
    (fp : X' ⟶ Z) (g : X.RationalMap X') : Prop where
  /-- `f` is a flipping contraction of the lc log pair `(X, Δ)`. -/
  isFlippingContraction : IsFlippingContraction sX sZ n K Δ f
  /-- `fp` is projective. -/
  isGrothendieckProjective : MMP.IsGrothendieckProjective fp
  /-- `g` is a `(K + Δ)`-flip of `f`, with `X'` a normal variety. -/
  isFlip : MMP.Flips.IsFlip k sX sZ sX' (Divisor.toRDivisor K + Δ) f fp g

end MMP.BCHM
