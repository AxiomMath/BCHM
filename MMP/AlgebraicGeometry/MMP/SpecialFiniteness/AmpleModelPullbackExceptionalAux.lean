module

public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# Rational maps composed with birational morphisms (deprecated module)

The lemmas formerly here are library results, in the modules this one re-exports:

* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_toRationalMap_comp`: for a dominant
  morphism `f : X' ⟶ X` of integral schemes and a rational map `g : X ⤏ Z`, the point
  `Spec k(X') ⟶ Z` of `g ∘ f` is `Spec k(X') ⟶ Spec k(X) ⟶ Z`;
* `MMP.Flips.RationalMap.IsOver.toRationalMap_comp`: if `g` is a map over `S`, so is `g ∘ f`;
* `MMP.Mori.IsBirationalMorphism.exists_isInverse_compHom_of_fromFunctionField`: a birational
  morphism `p` with `q = g ∘ p` at the generic point has an inverse `h` with `q ∘ h = g`;
* `MMP.Mori.IsBirationalMorphism.exists_isInverse_compHom_comp`: a resolution `p'` of `g ∘ f` is
  a resolution `p' ≫ f` of `g`;
* `MMP.Flips.IsRCartierPullback.isRCartier`: a divisor with an `ℝ`-Cartier pull-back is
  `ℝ`-Cartier.
-/
