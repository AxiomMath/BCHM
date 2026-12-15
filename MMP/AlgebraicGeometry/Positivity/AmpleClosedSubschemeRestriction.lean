module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.CartierDivisorSheafSections
public import MMP.AlgebraicGeometry.Positivity.AmpleAdjunctionRestriction

/-!
# Ample Cartier divisors restrict to ample divisors on closed subschemes

Let `L` be a Cartier divisor on a scheme `X` whose invertible sheaf `𝒪_X(L)` is ample, and let
`i : Y ⟶ X` be a closed immersion. Then `𝒪_Y(L) = i^*𝒪_X(L)` is ample on `Y`: a closed immersion
is affine, and the pull-back of an ample invertible sheaf along an affine morphism is ample.

## Main results

* `CartierDivisor.isAmple_pullback_sheaf_of_isClosedImmersion`: the pull-back of an ample Cartier
  divisor along a closed immersion is ample.

## Implementation notes

A closed subscheme `Y ⊆ X` is given by a closed immersion `i : Y ⟶ X`, and `𝒪_Y(L)` is the
pull-back `i^*𝒪_X(L)` of the invertible sheaf `CartierDivisor.sheaf L`. Ampleness of a Cartier
divisor is ampleness of its invertible sheaf, `Stacks.Ample.IsAmple`.

## References

* [Stacks Project, Tag 01PU](https://stacks.math.columbia.edu/tag/01PU)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.CartierDivisor

/-- **Restriction of an ample divisor to a closed subscheme.** If `L` is an ample Cartier divisor
on `X` and `i : Y ⟶ X` is a closed immersion, then `𝒪_Y(L) = i^*𝒪_X(L)` is ample on `Y`. -/
@[mmp "lem_mmp_foundation_ample_restriction"]
public theorem isAmple_pullback_sheaf_of_isClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (L : X.CartierDivisor) (hL : Stacks.Ample.IsAmple X (sheaf L)) :
    Stacks.Ample.IsAmple Y ((Scheme.Modules.pullback i).obj (sheaf L)) := by
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).2
    (Scheme.Modules.isAmple_pullback_of_isClosedImmersion i _
      ((Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 hL))

end MMP.CartierDivisor
