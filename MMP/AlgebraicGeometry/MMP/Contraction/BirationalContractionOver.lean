module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# Birational contractions over a base

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties. A rational map
`φ : X ⤏ Y` is a *birational contraction over `U`* if it is a modification (a birational map),
it is a map over `U` (`π_Y ∘ φ = π` as maps), it is a morphism in codimension one (the complement
of its domain of definition has codimension at least two), and no prime divisor of `Y` is
`φ⁻¹`-exceptional: every prime divisor of `Y` is the push-forward `φ_* P` of a prime divisor `P`
of `X`. In other words `φ⁻¹` contracts no divisor.

## Main definitions

* `RationalMap.IsBirationalContractionOver`: `φ : X ⤏ Y` is a birational contraction over `U`.

## Implementation notes

The projectivity of `π` and `π_Y` is part of the predicate. The normality of `X`, `Y` and `U` is
not: the notions involved (birational maps, maps over `U`, codimension of the complement of the
domain, push-forward of prime divisors) are defined for arbitrary schemes, and normality is a
hypothesis of the results about birational contractions rather than of the definition.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

variable {X Y U : Scheme.{u}}

/-- For projective morphisms `π : X ⟶ U` and `π_Y : Y ⟶ U`, a rational map `φ : X ⤏ Y` is a
*birational contraction over `U`* if it is a modification which is a map over `U` and a morphism in
codimension one, such that no prime divisor of `Y` is `φ⁻¹`-exceptional. -/
@[mmp "def_voc_birational_contraction"]
public structure IsBirationalContractionOver (π : X ⟶ U) (πY : Y ⟶ U) (φ : X.RationalMap Y) :
    Prop where
  /-- `π : X ⟶ U` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective π
  /-- `π_Y : Y ⟶ U` is projective. -/
  isGrothendieckProjective_target : IsGrothendieckProjective πY
  /-- `φ` is a modification. -/
  isBirational : Mori.RationalMap.IsBirational φ
  /-- `φ` is a map over `U`: `π_Y ∘ φ = π`. -/
  isOver : Flips.RationalMap.IsOver π πY φ
  /-- `φ` is a morphism in codimension one. -/
  isMorphismInCodimOne : Flips.RationalMap.IsMorphismInCodimOne φ
  /-- No prime divisor of `Y` is `φ⁻¹`-exceptional. -/
  not_isInverseExceptional :
    ∀ F : Mori.PrimeDivisor Y, ¬ Flips.RationalMap.IsInverseExceptional φ F

end MMP.BCHM.RationalMap

end
