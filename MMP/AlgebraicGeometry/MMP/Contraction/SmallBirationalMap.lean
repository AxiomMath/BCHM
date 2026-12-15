module

public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver

/-!
# Small birational maps over a base

Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms. A birational contraction `φ : X ⤏ Y`
over `U` is a *small birational map over `U`* if its inverse `φ⁻¹ : Y ⤏ X` is also a birational
contraction over `U`. Equivalently, neither `φ` nor `φ⁻¹` contracts a divisor, and both are
morphisms in codimension one.

## Main definitions

* `RationalMap.IsSmallBirationalMapOver`: `φ : X ⤏ Y` is a small birational map over `U`.

## Implementation notes

The inverse of `φ` is recorded as a rational map `ψ : Y ⤏ X` with
`Mori.RationalMap.IsInverse φ ψ`. The inverse of a birational map is unique, so asking that *some*
inverse be a birational contraction over `U` is the same as asking it of *the* inverse.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

variable {X Y U : Scheme.{u}}

/-- For projective morphisms `π : X ⟶ U` and `πY : Y ⟶ U`, a rational map `φ : X ⤏ Y` is a
*small birational map over `U`* if it is a birational contraction over `U` whose inverse
`φ⁻¹ : Y ⤏ X` is also a birational contraction over `U`. -/
@[mmp "def_voc_small_birational_map"]
public structure IsSmallBirationalMapOver (π : X ⟶ U) (πY : Y ⟶ U) (φ : X.RationalMap Y) :
    Prop where
  /-- `φ` is a birational contraction over `U`. -/
  isBirationalContractionOver : IsBirationalContractionOver π πY φ
  /-- The inverse `φ⁻¹ : Y ⤏ X` is a birational contraction over `U`. -/
  exists_isInverse :
    ∃ ψ : Y.RationalMap X, Mori.RationalMap.IsInverse φ ψ ∧ IsBirationalContractionOver πY π ψ

end MMP.BCHM.RationalMap

end
