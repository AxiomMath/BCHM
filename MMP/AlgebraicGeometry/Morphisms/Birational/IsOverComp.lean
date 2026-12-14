module

public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution

/-!
# Maps over a base through a birational morphism

Let `f : Z ⟶ X` be a birational morphism of integral schemes and `ψ : X ⤏ W` a rational map. If
the composite `ψ ∘ f : Z ⤏ W` is a map over a base `S`, for the structure morphisms `f ≫ π` and
`π_W`, then `ψ` itself is a map over `S`. Both sides of `π_W ∘ ψ = π` are determined by their
values at the generic point, and `Spec k(Z) ⟶ Spec k(X)` is an isomorphism since `f` induces an
isomorphism of function fields.

## Main results

* `MMP.Flips.RationalMap.IsOver.of_toRationalMap_comp`: if `ψ ∘ f` is a map over `S` for a
  birational morphism `f`, so is `ψ`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.RationalMap

/-- If `f : Z ⟶ X` is a birational morphism of integral schemes and `ψ ∘ f` is a map over `S`
(with `Z` over `S` through `f ≫ π`), then `ψ` is a map over `S`. -/
theorem IsOver.of_toRationalMap_comp {Z X W S : Scheme.{u}} [IsIntegral Z] [IsIntegral X]
    {f : Z ⟶ X} [IsDominant f] (hf : Mori.IsBirationalMorphism f) {ψ : X.RationalMap W}
    {π : X ⟶ S} {πW : W ⟶ S} (h : IsOver (f ≫ π) πW (f.toRationalMap.comp ψ)) :
    IsOver π πW ψ := by
  unfold IsOver at h ⊢
  have : IsIso (CommRingCat.ofHom (functionFieldMap f)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf.functionFieldMap_bijective
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  have h1 := congrArg Scheme.RationalMap.fromFunctionField h
  rw [fromFunctionField_compHom, Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
    fromFunctionField_hom, ← Category.assoc _ f π, ← functionFieldMap_fromSpecStalk,
    Category.assoc, Category.assoc] at h1
  rw [fromFunctionField_compHom, fromFunctionField_hom]
  exact (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap f)))).1 h1

end MMP.Flips.RationalMap
