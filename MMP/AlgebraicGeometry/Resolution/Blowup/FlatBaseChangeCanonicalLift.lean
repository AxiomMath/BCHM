module

public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatPullback

/-!
# Blowing up commutes with flat base change

Let `X` be a scheme, `I ⊆ 𝒪_X` a quasi-coherent ideal sheaf and `g : T → X` a flat morphism.
The blow-up `Bl_{g⁻¹I}T` of `T` along the inverse image ideal `g⁻¹I · 𝒪_T` is isomorphic over
`T` to the fibre product `Bl_I X ×_X T`. Equivalently, the square formed by the morphism
`Bl_{g⁻¹I}T → Bl_I X` given by the universal property of `Bl_I X`, the blow-up morphisms
`Bl_{g⁻¹I}T → T` and `Bl_I X → X`, and `g` is cartesian.

## Main results

* `Resolution.isPullback_canonicalLift_blowUpToBase_of_flat`: for flat `g : T ⟶ X`, the square
  `Bl_{g⁻¹I}T → Bl_I X`, `Bl_{g⁻¹I}T → T`, `Bl_I X → X`, `T → X` is a pullback square.

## Implementation notes

The ideal `I` is a `Scheme.IdealSheafData`, and its inverse image `g⁻¹I · 𝒪_T` is
`Scheme.IdealSheafData.comap`. The isomorphism `Bl_{g⁻¹I}T ≅ Bl_I X ×_X T` over `T` is stated
as a cartesian square, which also identifies the first projection with the morphism
`Resolution.canonicalLift`; the isomorphism itself is `CategoryTheory.IsPullback.isoPullback`.
No noetherian or coherence hypotheses on `X`, `T` or `I` are needed.

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Resolution

/-- Blowing up commutes with flat base change: for a flat morphism `g : T ⟶ X` and an ideal
sheaf `I` on `X`, `Bl_{g⁻¹I}T ≅ Bl_I X ×_X T` over `T`, the square formed by the canonical lift
`Bl_{g⁻¹I}T ⟶ Bl_I X`, the blow-up morphism `Bl_{g⁻¹I}T ⟶ T`, `Bl_I X ⟶ X` and `g` being
cartesian. -/
@[mmp "lem_tsr_lib_blowup_flat_base_change"]
public theorem isPullback_canonicalLift_blowUpToBase_of_flat {X T : Scheme.{u}}
    (I : X.IdealSheafData) (g : T ⟶ X) [Flat g] :
    IsPullback (canonicalLift g I) (blowUpToBase (I.comap g)) (blowUpToBase I) g :=
  (Kollar.isPullback_canonicalLift_of_flat g I).flip

end MMP.Resolution
