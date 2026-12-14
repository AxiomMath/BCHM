module

public import Mathlib
public import MMP.Attr

/-!
# The generic fibre is homeomorphic to the preimage of the generic point

For a morphism of schemes `π : X ⟶ U` with `U` irreducible and generic point `η`, the projection
`j : X_η ⟶ X` from the generic fibre `X_η = X ×_U Spec κ(η)` is a topological embedding with image
`π⁻¹(η)`, hence a homeomorphism of `X_η` onto the subspace `π⁻¹(η)` of `X`.

## Main results

* `isEmbedding_fiberι_genericPoint_and_range_eq`: the projection `π.fiberι (genericPoint U)` is
  an embedding with range `π ⁻¹' {genericPoint U}`.

## Implementation notes

`isEmbedding_fiberι_genericPoint_and_range_eq` holds for an arbitrary morphism of schemes
`π : X ⟶ U` with `U` irreducible, whereas [BCHM] considers a dominant morphism from a normal
complex variety to a variety. For every point `y` of `U`, the projection from the scheme-theoretic
fibre over `y` is a homeomorphism onto the set-theoretic fibre `π⁻¹(y)`, and irreducibility of `U`
is needed only for the generic point `η` to exist. The homeomorphism `X_η ≃ π⁻¹(η)` is expressed as
`Topology.IsEmbedding j ∧ Set.range j = π ⁻¹' {η}` rather than through
`AlgebraicGeometry.Scheme.Hom.fiberHomeo`, since `AlgebraicGeometry.Scheme.Hom.fiberHomeo` does not
record that the homeomorphism is induced by `j`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- The projection `j : X_η ⟶ X` from the generic fibre of `π : X ⟶ U` is a homeomorphism onto
the subspace `π⁻¹(η)` of `X`, where `η` is the generic point of `U`. -/
@[mmp "lem_bpr_generic_fibre_homeomorphism"]
public theorem isEmbedding_fiberι_genericPoint_and_range_eq {X U : Scheme.{u}} (π : X ⟶ U)
    [IrreducibleSpace U] :
    Topology.IsEmbedding (π.fiberι (genericPoint U)) ∧
      Set.range (π.fiberι (genericPoint U)) = π ⁻¹' {genericPoint U} := by
  exact ⟨(π.fiberι _).isEmbedding, π.range_fiberι _⟩

end MMP.Scheme.Hom

end
