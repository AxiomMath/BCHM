module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GenericFibre.SteinField
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange

/-!
# The generic fibre is projective over the Stein field

Let `π : X ⟶ U` be a projective morphism to an irreducible scheme with generic point `η`, let
`X_η = π.fiber η` be its generic fibre and `K' = Γ(X_η, 𝒪_{X_η})` its Stein field
`π.steinField`. Then `X_η` is projective over `Spec K'` through the canonical morphism
`X_η ⟶ Spec Γ(X_η, 𝒪_{X_η})`. Indeed `X_η` is projective over `Spec κ(η)`, and the structure
morphism `X_η ⟶ Spec κ(η)` factors through `Spec K' ⟶ Spec κ(η)`, which is affine, hence
separated; a morphism whose composite with a separated morphism is projective is itself
projective.

## Main results

* `Scheme.Hom.isGrothendieckProjective_toSpecΓ_fiber_genericPoint`: the generic fibre of a
  projective morphism is projective over the spectrum of its Stein field.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal projective complex varieties, so
that `K'` is a field finite over the function field of `U`. Here only projectivity of `π` and
irreducibility of `U` (so that the generic point exists) are assumed, and the field structure
on `K'` is not used.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [Stacks, Tag 0C4P]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- The generic fibre `X_η` of a projective morphism `π : X ⟶ U` to an irreducible scheme is
projective over the spectrum of the Stein field `π.steinField = Γ(X_η, 𝒪_{X_η})`, through the
canonical morphism `X_η ⟶ Spec Γ(X_η, 𝒪_{X_η})`. -/
@[mmp "lem_bfd_generic_fibre_projective_stein"]
public theorem isGrothendieckProjective_toSpecΓ_fiber_genericPoint {X U : Scheme.{u}}
    [IrreducibleSpace U] (π : X ⟶ U) (hπ : IsGrothendieckProjective π) :
    IsGrothendieckProjective
      ((π.fiber (genericPoint U)).toSpecΓ : π.fiber (genericPoint U) ⟶ Spec π.steinField) := by
  have h : IsGrothendieckProjective (π.fiberToSpecResidueField (genericPoint U)) :=
    IsProjective.of_isPullback
      (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip hπ
  set F := π.fiber (genericPoint U)
  set g := π.fiberToSpecResidueField (genericPoint U)
  let κ := Spec (U.residueField (genericPoint U))
  let s : Spec Γ(F, ⊤) ⟶ κ := Spec.map g.appTop ≫ κ.isoSpec.inv
  have hs : F.toSpecΓ ≫ s = g := by
    have := Scheme.toSpecΓ_naturality g
    rw [← Scheme.isoSpec_hom κ] at this
    simp only [s]
    rw [← Category.assoc, ← this]
    simp
  have : IsSeparated s := by
    simp only [s]
    infer_instance
  exact AlgebraicGeometry.IsProjective.of_comp F.toSpecΓ s (hs ▸ h)

end MMP.Scheme.Hom

end
