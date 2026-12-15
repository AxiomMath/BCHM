module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre

/-!
# Local rings of the generic fibre

Let `π : X ⟶ U` be a morphism to an integral scheme `U` with generic point `η`, and let
`j : X_η ⟶ X` be the projection from the generic fibre `X_η = X ×_U Spec κ(η)`. Then for every
point `y` of `X_η` the stalk map `𝒪_{X, j y} ⟶ 𝒪_{X_η, y}` is an isomorphism.

Locally, over an affine open `Spec A` of `U` and an affine open `Spec B` of `X` above it, the
generic fibre is `Spec (B ⊗_A K)` with `K = Frac A`; a prime of `B ⊗_A K` is a prime `𝔭` of `B`
with `𝔭 ∩ A = 0`, and `(B ⊗_A K)_𝔭 = B_𝔭` because every nonzero element of `A` is already a unit
in `B_𝔭`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι_genericPoint`: the projection from the
  generic fibre of a morphism to an integral scheme induces isomorphisms on stalks.

## Implementation notes

The statement is often given for a dominant morphism from a normal complex variety to a variety.
Only the integrality of `U` is used (so that `κ(η) = 𝒪_{U,η}`), and the statement is made for an
arbitrary morphism `π` to an integral scheme.
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- For a morphism `π : X ⟶ U` to an integral scheme, the projection `j : X_η ⟶ X` from the
generic fibre induces isomorphisms of local rings `𝒪_{X, j y} ≅ 𝒪_{X_η, y}`. -/
@[mmp "lem_bpr_generic_fibre_local_rings"]
public theorem isIso_stalkMap_fiberι_genericPoint {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (y : π.fiber (genericPoint U)) :
    IsIso ((π.fiberι (genericPoint U)).stalkMap y) :=
  AlgebraicGeometry.isIso_stalkMap_fiberι_genericPoint' π y

end AlgebraicGeometry.Scheme.Hom
