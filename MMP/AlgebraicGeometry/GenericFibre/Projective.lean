module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Fibres of a projective morphism are projective

Let `π : X ⟶ U` be a projective morphism and `u ∈ U` a point with residue field `κ(u)`. The fibre
`X_u = X ×_U Spec κ(u)` is projective over `Spec κ(u)`: projectivity is stable under base change,
and `X_u ⟶ Spec κ(u)` is the base change of `π` along `Spec κ(u) ⟶ U`. In particular, when `U`
is integral with generic point `η`, the generic fibre `X_η` is projective over `Spec K`, where
`K = κ(η)` is the function field of `U`.

## Main results

* `Scheme.Hom.isGrothendieckProjective_fiberToSpecResidueField`: the fibre of a projective
  morphism over any point is projective over the spectrum of the residue field.

## Implementation notes

Projectivity of the generic fibre is usually considered for a dominant projective morphism from
a normal complex variety to a complex variety. Dominance, normality and the complex structure are
not needed: `isGrothendieckProjective_fiberToSpecResidueField` holds for an arbitrary projective
morphism of schemes and an arbitrary point `u` of the base, and the generic fibre is the case
`u = genericPoint U`.
-/

open AlgebraicGeometry CategoryTheory

universe v

namespace MMP.Scheme.Hom

/-- The fibre `X_u ⟶ Spec κ(u)` of a projective morphism `π : X ⟶ U` over any point `u` is
projective. In particular, for `U` integral and `u` its generic point, the generic fibre is
projective over the function field of `U`. -/
@[mmp "lem_bpr_generic_fibre_projective"]
public theorem isGrothendieckProjective_fiberToSpecResidueField {X U : Scheme.{v}} (π : X ⟶ U)
    (hπ : IsGrothendieckProjective π) (u : U) :
    IsGrothendieckProjective (π.fiberToSpecResidueField u) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback π (U.fromSpecResidueField u)).flip hπ

end MMP.Scheme.Hom
