module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre

/-!
# The universal property of the blow-up

Let `X` be a scheme, `J ⊆ 𝒪_X` a quasi-coherent ideal sheaf and `π : Bl_J X ⟶ X` the blow-up of
`X` along `J`. If `g : Y ⟶ X` is a morphism such that the inverse image ideal `J 𝒪_Y` is
invertible, that is, defines an effective Cartier divisor on `Y`, then `g` factors uniquely
through `π`: there is exactly one `h : Y ⟶ Bl_J X` with `h ≫ π = g` (Stacks Project, Tag 0806).

## Main results

* `existsUnique_comp_blowUpToBase_eq`: a morphism along which the inverse image of the centre is
  an effective Cartier divisor factors uniquely through the blow-up.

## Implementation notes

Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`, which are quasi-coherent by
construction; the blow-up is `AlgebraicGeometry.blowUp` with projection
`AlgebraicGeometry.blowUpToBase`. The inverse image ideal `J 𝒪_Y` is
`AlgebraicGeometry.Scheme.IdealSheafData.comap`, and "invertible" is
`Stacks.Divisors.IsEffectiveCartierDivisor`. The Stacks Project assumes `J` of finite type; the
universal property holds for every quasi-coherent ideal, so that hypothesis is omitted.

## References

* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Universal property of the blow-up.** Let `I` be an ideal sheaf on `X` and `g : Y ⟶ X` a
morphism such that the inverse image ideal `I 𝒪_Y` is invertible (an effective Cartier divisor).
Then `g` factors uniquely through the blow-up `blowUpToBase I : blowUp I ⟶ X`. -/
@[mmp "lem_tzn1_qt_blowup_universal"]
public theorem existsUnique_comp_blowUpToBase_eq {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (g : Y ⟶ X) (hg : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g)) :
    ∃! h : Y ⟶ blowUp I, h ≫ blowUpToBase I = g :=
  ⟨blowUpLift I g hg, blowUpLift_comp I g hg, fun h hh => blowUpLift_unique I g hg h hh⟩

end MMP
