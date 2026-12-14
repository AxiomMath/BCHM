module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatPullback

/-!
# Blowing up commutes with flat base change

Let `φ : X₂ ⟶ X₁` be a flat morphism of schemes and `J` a quasi-coherent ideal sheaf on `X₁`,
with blow-up `Bl_J X₁ ⟶ X₁`. The inverse image ideal `J 𝒪_{X₂}` is `J.comap φ`, and the blow-up
of `X₂` along it is the base change of `Bl_J X₁ ⟶ X₁` along `φ`: the square formed by the two
blow-up morphisms, `φ`, and a morphism `Bl_{J 𝒪_{X₂}} X₂ ⟶ Bl_J X₁` is cartesian. In other words
`X₂ ×_{X₁} Bl_J X₁ ⟶ X₂` is the blow-up of `X₂` along `J 𝒪_{X₂}`.

## Main results

* `exists_isPullback_blowUpToBase_comap_of_flat`: the blow-up of `X₂` along `J.comap φ` is the
  fibre product `X₂ ×_{X₁} Bl_J X₁` over `X₂`.

## Implementation notes

* [Stacks, Tag 0805] assumes `J` of finite type. The statement holds for every quasi-coherent
  ideal sheaf, so that hypothesis is dropped.
* "`X₂ ×_{X₁} Bl_J X₁ ⟶ X₂` is the blow-up" is stated as a cartesian square
  (`CategoryTheory.IsPullback`) with left side `AlgebraicGeometry.blowUpToBase (J.comap φ)` and
  bottom side `φ`, which identifies `Bl_{J 𝒪_{X₂}} X₂` with the fibre product over `X₂`.

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Blowing up commutes with flat base change.** For a flat morphism `φ : X₂ ⟶ X₁` and a
quasi-coherent ideal sheaf `J` on `X₁`, the blow-up of `X₂` along the inverse image ideal
`J.comap φ` is the base change of the blow-up of `X₁` along `J`: there is a morphism
`h : Bl_{J.comap φ} X₂ ⟶ Bl_J X₁` making the square with the two blow-up morphisms and `φ`
cartesian. -/
@[mmp "lem_tzn1_qt_blowup_flat_base_change"]
public theorem exists_isPullback_blowUpToBase_comap_of_flat {X₁ X₂ : Scheme.{u}} (φ : X₂ ⟶ X₁)
    [Flat φ] (J : X₁.IdealSheafData) :
    ∃ h : blowUp (J.comap φ) ⟶ blowUp J,
      IsPullback (blowUpToBase (J.comap φ)) h φ (blowUpToBase J) :=
  AlgebraicGeometry.exists_isPullback_blowUpToBase_comap φ J

end MMP
