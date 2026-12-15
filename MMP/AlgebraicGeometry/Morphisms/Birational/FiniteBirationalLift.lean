module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.DominantFactorsThroughNormalization

/-!
# Lifting dominant morphisms from normal schemes through a finite birational morphism

Let `T` be a variety with normalization `ν : Tᵛ ⟶ T` and let `h : Y ⟶ T` be a dominant morphism
from a normal variety `Y`. Then there is a unique `hᵛ : Y ⟶ Tᵛ` with `hᵛ ≫ ν = h`.

## Main results

* `Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite_of_isDominant`: a dominant morphism
  from a normal integral scheme to an integral scheme `T` lifts uniquely through a finite
  birational morphism `ν : Tᵛ ⟶ T` of integral schemes.

## Implementation notes

The normalization of a variety is used only through the properties that `Tᵛ` is integral and
`ν` is finite and birational (`Mori.IsBirationalMorphism`); these are supplied by
`exists_normalization_of_isVariety`. Likewise the source of `h` is only required to be a normal
integral scheme. The statement is made in that generality; since `h = hᵛ ≫ ν`, the lift is
automatically a morphism over the base field.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- **Dominant morphisms from normal schemes factor through the normalization.** Let
`ν : Tᵛ ⟶ T` be a finite birational morphism of integral schemes, for instance the normalization
of a variety, and `h : Y ⟶ T` a dominant morphism from a normal integral scheme. Then there is a
unique morphism `hᵛ : Y ⟶ Tᵛ` with `hᵛ ≫ ν = h`. -/
@[mmp "lem_bfm_stacks_normalization_factor"]
public theorem IsBirationalMorphism.existsUnique_lift_of_isFinite_of_isDominant
    {T Tν Y : Scheme.{u}} [IsIntegral T] [IsIntegral Tν] {ν : Tν ⟶ T} [IsFinite ν]
    (hν : IsBirationalMorphism ν) [IsIntegral Y] [IsNormal Y] (h : Y ⟶ T) [IsDominant h] :
    ∃! hν' : Y ⟶ Tν, hν' ≫ ν = h :=
  hν.existsUnique_lift_of_isFinite h

end MMP.Mori
