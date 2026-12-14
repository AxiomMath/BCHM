module

public import MMP.Formalized.lem_bpr_generic_fibre_local_rings

/-!
# The generic fibre of a morphism from a normal scheme is normal

Let `π : X ⟶ U` be a morphism of schemes with `X` normal and `U` integral, let `η` be the
generic point of `U` and let `j : X_η ⟶ X` be the projection from the generic fibre
`X_η = X ×_U Spec κ(η)`. Then `X_η` is normal. Indeed, for every point `y` of `X_η` the map of
local rings `𝒪_{X, j(y)} ⟶ 𝒪_{X_η, y}` is an isomorphism, so every local ring of `X_η` is an
integrally closed domain.

## Main results

* `Scheme.Hom.isNormal_fiber_genericPoint`: the generic fibre `π.fiber (genericPoint U)` of a
  morphism from a normal scheme to an integral scheme is normal.

## Implementation notes

In [BCHM] the result is stated for a dominant morphism from a normal complex variety to a
variety. Only normality of `X` and integrality of `U` are used: integrality of `U` makes the
local rings of the generic fibre agree with those of `X`, and normality is a condition on local
rings. Dominance, finiteness conditions and the base field `ℂ` are not needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- The generic fibre `X_η` of a morphism `π : X ⟶ U` from a normal scheme to an integral scheme
is normal, where `η` is the generic point of `U`. -/
@[mmp "lem_bpr_generic_fibre_normal"]
public theorem isNormal_fiber_genericPoint {X U : Scheme.{u}} [IsNormal X] [IsIntegral U]
    (π : X ⟶ U) : IsNormal (π.fiber (genericPoint U)) := by
  refine
    { stalk_isDomain := fun p => ?_
      stalk_normal := fun p => ?_ }
  · have := Scheme.Hom.isIso_stalkMap_fiberι_genericPoint π p
    exact Function.Injective.isDomain _
      (asIso ((π.fiberι _).stalkMap p)).commRingCatIsoToRingEquiv.symm.injective
  · have := Scheme.Hom.isIso_stalkMap_fiberι_genericPoint π p
    have := IsNormal.stalk_normal (X := X) ((π.fiberι _) p)
    exact IsIntegrallyClosed.of_equiv
      (asIso ((π.fiberι _).stalkMap p)).commRingCatIsoToRingEquiv

end MMP.Scheme.Hom

end
