module
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Normalization.Birational

/-!
# Birational morphisms onto normal schemes

A birational morphism of integral schemes that is an integral morphism and whose target is
normal is an isomorphism.

## Main results

* `MMP.Mori.IsBirationalMorphism.isIso_of_isIntegralHom`: a birational integral morphism of
  integral schemes with normal target is an isomorphism.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- A birational morphism from an integral scheme to a normal integral scheme that is an integral
morphism is an isomorphism. -/
@[mmp "lem_bqp_finite_birational_normal"]
public theorem IsBirationalMorphism.isIso_of_isIntegralHom {X Y : Scheme.{u}} [IsIntegral X]
    [IsNormal X] [IsIntegral Y] {g : Y ⟶ X} [IsIntegralHom g] (hg : IsBirationalMorphism g) :
    IsIso g := by
  have := hg.isDominant
  have := g.isIso_fromNormalization_of_bijective_functionFieldMap hg.functionFieldMap_bijective
  rw [← g.toNormalization_fromNormalization]
  infer_instance

end MMP.Mori
