module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.IntegralScheme
public import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical

/-!
# The universal property of the normalization for dominant morphisms

Let `V` be an integral scheme and `ν : Vᵛ ⟶ V` its normalization
`AlgebraicGeometry.Scheme.normalization`. A dominant morphism `h : W ⟶ V` from a normal integral
scheme `W` sends the generic point of `W` to the generic point of `V`, and so factors uniquely
through `ν`: there is a unique `hᵛ : W ⟶ Vᵛ` with `hᵛ ≫ ν = h`.

## Main results

* `existsUnique_lift_normalization_of_isDominant`: a dominant morphism from a normal integral
  scheme to an integral scheme lifts uniquely through the normalization.

## Implementation notes

`existsUnique_lift_normalization_of_isDominant` assumes only that `V` and `W` are integral and
that `W` is normal. A variety (`AlgebraicGeometry.IsVariety`) is integral, so it applies to a
dominant morphism from a normal variety `W` to a variety `V`, and the lift is a morphism over the
base field since `hᵛ ≫ ν = h`.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Threefold

/-- **The universal property of the normalization for dominant morphisms.** Let `V` be an
integral scheme with normalization `ν : Vᵛ ⟶ V`, and `h : W ⟶ V` a dominant morphism from a
normal integral scheme. Then there is a unique morphism `hᵛ : W ⟶ Vᵛ` with `hᵛ ≫ ν = h`. -/
@[mmp "lem_mmp_threefold_normalization_universal"]
public theorem existsUnique_lift_normalization_of_isDominant {V W : Scheme.{u}} [IsIntegral V]
    [IsIntegral W] [IsNormal W] (h : W ⟶ V) [IsDominant h] :
    ∃! g : W ⟶ V.normalizationScheme (finite_irreducibleComponents_of_isIntegral V),
      g ≫ V.normalization (finite_irreducibleComponents_of_isIntegral V) = h := by
  refine Scheme.existsUnique_lift_normalization (finite_irreducibleComponents_of_isIntegral V) h
    fun ⟨η, hη⟩ ↦ ?_
  obtain rfl : η = genericPoint W := by rwa [genericPoints_eq_singleton] at hη
  change h (genericPoint W) ∈ genericPoints V
  rw [genericPoint_eq_of_isDominant h, genericPoints_eq_singleton]
  rfl

end MMP.Threefold
