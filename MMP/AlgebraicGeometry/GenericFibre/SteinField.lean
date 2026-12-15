module
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The Stein field of a morphism

Let `π : X ⟶ U` be a morphism of schemes with `U` irreducible, with generic point `η`, and let
`X_η = X ×_U Spec κ(η)` be the generic fibre of `π`. The *Stein field* of `π` is the ring
`K' = Γ(X_η, 𝒪_{X_η})` of global functions on the generic fibre. The generic fibre is a scheme
over `Spec K'` through the canonical morphism `X_η ⟶ Spec Γ(X_η, 𝒪_{X_η})`, which is
`AlgebraicGeometry.Scheme.toSpecΓ`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.steinField`: the ring `Γ(X_η, 𝒪_{X_η})` of global functions on
  the generic fibre of `π`.

## Implementation notes

The source takes `π` a dominant morphism of complex varieties, in which case `K'` is a field
(a finite extension of the function field of `U` when `π` is proper). The definition only needs
`U` irreducible, so that the generic point exists, and makes sense as a commutative ring in
general; no field structure is part of the definition. The structure morphism of `X_η` over
`Spec K'` is `(π.fiber (genericPoint U)).toSpecΓ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The *Stein field* of a morphism `π : X ⟶ U` to an irreducible scheme: the ring
`Γ(X_η, 𝒪_{X_η})` of global functions on the generic fibre `X_η = π.fiber (genericPoint U)`.
The generic fibre lies over `Spec π.steinField` via `(π.fiber (genericPoint U)).toSpecΓ`. -/
@[mmp "def_bfd_stein_field"]
public abbrev steinField {X U : Scheme.{u}} [IrreducibleSpace U] (π : X ⟶ U) : CommRingCat.{u} :=
  Γ(π.fiber (genericPoint U), ⊤)

end AlgebraicGeometry.Scheme.Hom

end
