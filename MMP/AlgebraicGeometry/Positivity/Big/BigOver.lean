module

public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative

/-!
# `ℝ`-divisors big over a base

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a variety `U`, let `η` be
the generic point of `U` and put `d = dim X - dim U`. For a coherent `𝒪_X`-module `ℱ` write
`h⁰_η(ℱ) = dim_{κ(η)} (π_* ℱ)_η`, the dimension of the sections of `ℱ` on the generic fibre.
An `ℝ`-divisor `D` on `X` is *big over `U`* (*`π`-big*) if `π` is dominant and
`limsup_{m → ∞} h⁰_η(𝒪_X(⌊mD⌋)) / m^d > 0`. An `ℝ`-divisor big over `Spec ℂ` is called *big*.

## Main definitions

* `RDivisor.IsBigOver`: the `ℝ`-divisor `D` is big over `U` along `π`.

## Implementation notes

The variety `X` is an irreducible, locally Noetherian normal scheme and `U` is an arbitrary scheme.
The generic point `η` of `U` is taken as the image `π(ξ_X)` of the generic point of `X`; since `π`
is dominant, `π(ξ_X)` is the generic point of `U`. The number `h⁰_η(ℱ)` is
`relativeGenericRank π ℱ`, the dimension over `κ(η)` of `κ(η) ⊗ (π_* ℱ)_η`; at the generic point
of an integral scheme the local ring is the field `κ(η)`, so `h⁰_η(ℱ) = dim_{κ(η)} (π_* ℱ)_η`. The
sheaf `𝒪_X(⌊mD⌋)` is the divisorial sheaf of the round-down `⌊mD⌋`, and `m` runs over the natural
numbers.

The dimensions of `X` and `U` are required to be finite, as for varieties, and `d = dim X - dim U`
is truncated subtraction of natural numbers. The `lim sup` of the sequence `h⁰_η(𝒪_X(⌊mD⌋)) / m^d`
is taken in `ℝ≥0∞`, so an unbounded sequence has `lim sup` equal to `∞` (in `ℝ` an unbounded
sequence would have junk value `0`). The predicate `IsBigOver π D` requires `π` to be projective.
Bigness (over `Spec ℂ`) is `IsBigOver` for the structure morphism of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped ENNReal

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X]

/-- An `ℝ`-divisor `D` on `X` is *big over `U`* along `π : X ⟶ U` if `π` is projective and
dominant, `X` and `U` have finite dimensions `a` and `b`, and, with `d = a - b`,
`limsup_{m → ∞} h⁰_η(𝒪_X(⌊mD⌋)) / m^d > 0`, where `h⁰_η(ℱ)` is the dimension over `κ(η)` of the
stalk of `π_* ℱ` at the generic point `η = π(ξ_X)` of `U`. -/
@[expose, mmp "def_voc_relatively_big"]
public def IsBigOver (π : X ⟶ U) (D : RDivisor X) : Prop :=
  IsGrothendieckProjective π ∧ IsDominant π ∧
    ∃ a b : ℕ, topologicalKrullDim X = a ∧ topologicalKrullDim U = b ∧
      0 < Filter.limsup (fun m : ℕ =>
        (relativeGenericRank π (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf :
            ℝ≥0∞) / (m : ℝ≥0∞) ^ (a - b)) Filter.atTop

end RDivisor

end MMP.Mori
