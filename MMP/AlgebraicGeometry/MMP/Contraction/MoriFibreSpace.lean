module

public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Mori fibre spaces

A *Mori fibre space* of a log canonical log pair `(X, Δ)` is a projective morphism `f : X ⟶ Z` of
normal varieties such that `X` is `ℚ`-factorial, `f` is a contraction (`𝒪_Z ⟶ f_* 𝒪_X` is an
isomorphism) with relative Picard number `ρ(X/Z) = 1` and `dim Z < dim X`, and `-(K_X + Δ)` is
`f`-ample.

## Main definitions

* `BCHM.IsMoriFibreSpace`: `f : X ⟶ Z` is a Mori fibre space of the lc pair `(X, Δ)`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sZ : Z ⟶ Spec k`,
for an arbitrary field `k` rather than over `ℂ`. The dimension `n` of `X` and a canonical
divisor `K` of `X` are explicit arguments.

Being log canonical is `Flips.IsLogCanonical`: it contains that `X` is a normal variety, that `Δ`
is a boundary (in particular effective), that `K` is a canonical divisor and that `K + Δ` is
`ℝ`-Cartier, so it implies that `(X, Δ)` is a log pair (`BCHM.IsLogPair`). Projectivity of `f` is
`IsGrothendieckProjective`, `ℚ`-factoriality is `Fourfold.IsQFactorial`, contractions are
`Flips.IsContraction`, the relative Picard number is `Flips.relativePicardNumber`, dimensions are
Krull dimensions of the underlying spaces, and relative ampleness of `ℝ`-Cartier divisors is
`Flips.IsRelativelyAmple`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.9.5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- A projective morphism `f : X ⟶ Z` of normal varieties is a *Mori fibre space* of the log
canonical pair `(X, Δ)`, with canonical divisor `K` of `X` of dimension `n`, if `X` is
`ℚ`-factorial, `f` is a contraction with `ρ(X/Z) = 1` and `dim Z < dim X`, and `-(K + Δ)` is
`f`-ample. -/
@[mmp "def_voc_mori_fibre_space"]
public structure IsMoriFibreSpace (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (f : X ⟶ Z) : Prop where
  /-- `(X, Δ)` is a log canonical pair with canonical divisor `K`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX n K Δ
  /-- `Z` is a normal variety. -/
  isNormalVariety_target : IsNormalVariety k sZ
  /-- `f` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective f
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : MMP.Fourfold.IsQFactorial sX
  /-- `f` is a contraction. -/
  isContraction : MMP.Flips.IsContraction k sZ sX f
  /-- `ρ(X/Z) = 1`. -/
  relativePicardNumber_eq_one : MMP.Flips.relativePicardNumber sX f = 1
  /-- `dim Z < dim X`. -/
  dim_lt : topologicalKrullDim Z < topologicalKrullDim X
  /-- `-(K + Δ)` is `f`-ample. -/
  isRelativelyAmple : MMP.Flips.IsRelativelyAmple f (-(Divisor.toRDivisor K + Δ))

end MMP.BCHM

end
