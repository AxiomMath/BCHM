module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Rational maps to a projective scheme over a base are morphisms in codimension one

For a normal variety `X` over a field `k`, a morphism `π : X ⟶ U` and a projective morphism
`πZ : Z ⟶ U`, every rational map `g : X ⤏ Z` with `πZ ∘ g = π` is a morphism in codimension one:
the complement of the domain of definition of `g` has codimension at least two. Every projective
morphism is proper, and `Flips.RationalMap.isMorphismInCodimOne_of_isOver` proves the same
conclusion assuming only that `πZ` is proper.

## Main results

* `BCHM.RationalMap.isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective`: a rational map
  `g : X ⤏ Z` over `U` from a normal variety to a projective `U`-scheme is a morphism in
  codimension one.

## Implementation notes

That `g` is a map over `U` is expressed by `Flips.RationalMap.IsOver π πZ g`, which says
`πZ ∘ g = π` as rational maps, and projectivity of `πZ` by `IsGrothendieckProjective πZ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

/-- For a normal variety `X` over `k`, a morphism `π : X ⟶ U` and a projective morphism
`πZ : Z ⟶ U`, every rational map `g : X ⤏ Z` with `πZ ∘ g = π` is a morphism in codimension one:
the complement of the domain of definition of `g` has codimension at least two. -/
@[mmp "lem_bcv_model_codim_one"]
public theorem isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective {k : Type u} [Field k]
    {X Z U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : Mori.IsNormalVariety k sX)
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπZ : IsGrothendieckProjective πZ) {g : X.RationalMap Z}
    (hg : Flips.RationalMap.IsOver π πZ g) :
    Flips.RationalMap.IsMorphismInCodimOne g := by
  haveI : IsProper πZ := IsProjective.isProper hπZ
  exact Flips.RationalMap.isMorphismInCodimOne_of_isOver hX π πZ g hg

end MMP.BCHM.RationalMap
