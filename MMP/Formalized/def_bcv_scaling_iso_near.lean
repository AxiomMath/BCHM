module
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# Rational maps which are isomorphisms near a subset

Let `φ : X ⤏ Y` be a rational map of schemes and `S ⊆ X` a subset. The map `φ` is an
*isomorphism near `S`* if there are opens `O ⊆ X` containing `S` and `O' ⊆ Y` such that `φ` is
defined on `O` and its restriction `O → O'` is an isomorphism.

## Main definitions

* `RationalMap.IsIsoNear`: `φ` is an isomorphism near `S`.

## Implementation notes

That `φ` is defined on `O` and restricts there to an isomorphism `ι : O ≅ O'` is the existence
of a representative `g` of `φ` whose domain contains `O` and whose restriction to `O` is `ι`
followed by the inclusion of `O'`. In [BCHM] `φ` is a birational map of normal varieties; the
definition makes sense for any rational map of schemes, and is stated so.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RationalMap

variable {X Y : Scheme.{u}}

/-- A rational map `φ : X ⤏ Y` is an *isomorphism near* a subset `S ⊆ X` if there are opens
`O ⊆ X` containing `S` and `O' ⊆ Y` and an isomorphism `ι : O ≅ O'` such that some
representative `g` of `φ` is defined on `O` and restricts there to `ι` followed by the
inclusion of `O'`. -/
@[expose, mmp "def_bcv_scaling_iso_near"]
public def IsIsoNear (φ : RationalMap X Y) (S : Set X) : Prop :=
  ∃ (O : X.Opens) (O' : Y.Opens), S ⊆ O ∧ ∃ ι : O.toScheme ≅ O'.toScheme,
    ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι

end MMP.Mori.RationalMap
