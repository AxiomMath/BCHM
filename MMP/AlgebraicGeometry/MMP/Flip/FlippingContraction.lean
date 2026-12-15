module

public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Flipping contractions of lc log pairs

Let `(X, Δ)` be an lc log pair and `f : X ⟶ Z` a projective morphism of normal varieties. Then
`f` is a *flipping contraction* of `(X, Δ)` if `X` is `ℚ`-factorial, `f` is a small birational
contraction with relative Picard number `ρ(X/Z) = 1`, and `-(K_X + Δ)` is `f`-ample.

## Main definitions

* `BCHM.IsFlippingContraction`: `f` is a flipping contraction of the lc log pair `(X, Δ)`.

## Implementation notes

The canonical divisor `K_X` (of dimension `n`) is an explicit argument, as in
`Flips.IsLogCanonical`: both the log canonicity of `(X, Δ)` and the `f`-ampleness of `-(K_X + Δ)`
are stated for this `K_X`. Over `ℂ` neither depends on the choice of `K_X` in its linear
equivalence class.

The pair `(X, Δ)` being lc is `Flips.IsLogCanonical sX n K Δ`: `X` is a normal variety, `Δ` is a
boundary, `K` is a canonical divisor with `K + Δ` `ℝ`-Cartier, and every divisor with nonempty
centre on `X` has discrepancy `≥ -1`. This contains the condition that `(X, Δ)` is a log pair,
`BCHM.IsLogPair sX Δ`, which is therefore not repeated.

A small birational contraction is `Flips.IsSmall`; it contains that `f` is a proper morphism over
`k` of varieties with `𝒪_Z ≅ f_* 𝒪_X`. The relative Picard number is `Flips.relativePicardNumber`,
and `f`-ampleness of `-(K_X + Δ)` is `Flips.IsRelativelyAntiAmple`.

The base field is an arbitrary field `k`; [BCHM] works over `k = ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.9.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- A projective morphism `f : X ⟶ Z` of normal varieties over `k` is a *flipping contraction* of
the lc log pair `(X, Δ)`, with canonical divisor `K` of `X` of dimension `n`, if `X` is
`ℚ`-factorial, `f` is a small birational contraction with `ρ(X/Z) = 1`, and `-(K + Δ)` is
`f`-ample. -/
@[mmp "def_voc_flipping_contraction"]
public structure IsFlippingContraction (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (f : X ⟶ Z) :
    Prop where
  /-- The pair `(X, Δ)` is log canonical, computed with the canonical divisor `K`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX n K Δ
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : MMP.Fourfold.IsQFactorial sX
  /-- `Z` is a normal variety. -/
  isNormalVariety_target : IsNormalVariety k sZ
  /-- `f` is projective. -/
  isGrothendieckProjective : MMP.IsGrothendieckProjective f
  /-- `f` is a small birational contraction. -/
  isSmall : MMP.Flips.IsSmall k sZ sX f
  /-- `ρ(X/Z) = 1`. -/
  relativePicardNumber_eq_one : MMP.Flips.relativePicardNumber sX f = 1
  /-- `-(K + Δ)` is `f`-ample. -/
  isRelativelyAntiAmple : MMP.Flips.IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ)

end MMP.BCHM
