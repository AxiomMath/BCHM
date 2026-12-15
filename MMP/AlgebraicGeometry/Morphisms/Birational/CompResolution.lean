module

public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Rational maps composed with dominant morphisms, and their resolutions

Let `f : X' ⟶ X` be a dominant morphism of integral schemes and `g : X ⤏ Z` a rational map. The
point `Spec k(X') ⟶ Z` of the composite `g ∘ f` is `Spec k(X') ⟶ Spec k(X) ⟶ Z`, where the second
map is the point of `g` at the generic point of `X`. Since a rational map from an integral scheme
is determined by this point, `g ∘ f` is a map over a base `S` (for `f ≫ π`) whenever `g` is.

The same principle gives a criterion for a birational morphism `p : W ⟶ X` and a morphism
`q : W ⟶ Z` to resolve `g`, in the sense that `p` has an inverse `h` with `q ∘ h = g`: it suffices
that `q` and `g ∘ p` agree at the generic point of `W`. Consequently, if `f` is birational, a
resolution `p' : W ⟶ X'` of `g ∘ f` gives the resolution `p' ≫ f : W ⟶ X` of `g`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_toRationalMap_comp`: the point
  `Spec k(X') ⟶ Z` of `g ∘ f` is `Spec k(X') ⟶ Spec k(X) ⟶ Z`.
* `MMP.Flips.RationalMap.IsOver.toRationalMap_comp`: if `g` is a map over `S`, so is `g ∘ f`.
* `MMP.Mori.IsBirationalMorphism.exists_isInverse_compHom_of_fromFunctionField`: a birational
  morphism `p` with `q = g ∘ p` at the generic point has an inverse `h` with `q ∘ h = g`.
* `MMP.Mori.IsBirationalMorphism.exists_isInverse_compHom_comp`: a resolution `p'` of `g ∘ f` is
  a resolution `p' ≫ f` of `g`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

/-- The point `Spec k(X') ⟶ Z` of the composite `g ∘ f` of a dominant morphism `f : X' ⟶ X` of
integral schemes and a rational map `g : X ⤏ Z` is `Spec k(X') ⟶ Spec k(X) ⟶ Z`. -/
theorem AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_toRationalMap_comp
    {X' X Z : Scheme.{u}} [IsIntegral X'] [IsIntegral X] (f : X' ⟶ X) [IsDominant f]
    (g : X.RationalMap Z) :
    (f.toRationalMap.comp g).fromFunctionField =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫ g.fromFunctionField :=
  fromFunctionField_comp _ g _ <| by
    rw [functionFieldMap_fromSpecStalk, MMP.Flips.RationalMap.fromFunctionField_hom]

namespace MMP.Flips.RationalMap

/-- If `g : X ⤏ Z` is a map over `S`, then so is `g ∘ f` for a dominant morphism `f : X' ⟶ X` of
integral schemes, with `X'` over `S` through `f ≫ π`. -/
theorem IsOver.toRationalMap_comp {X' X Z S : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    {g : X.RationalMap Z} {π : X ⟶ S} {πZ : Z ⟶ S} (h : IsOver π πZ g) (f : X' ⟶ X)
    [IsDominant f] : IsOver (f ≫ π) πZ (f.toRationalMap.comp g) := by
  unfold IsOver at h ⊢
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [fromFunctionField_compHom, Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
    Category.assoc, ← fromFunctionField_compHom, h, fromFunctionField_hom, fromFunctionField_hom,
    ← Category.assoc, functionFieldMap_fromSpecStalk, Category.assoc]

end MMP.Flips.RationalMap

namespace MMP.Mori

/-- Let `p : W ⟶ X` be a birational morphism of integral schemes, `q : W ⟶ Z` a morphism and
`g : X ⤏ Z` a rational map. If an isomorphism `θ : Spec k(W) ≅ Spec k(X)` over `p` carries the
point of `g` at the generic point of `X` to that of `q`, then `p` has an inverse rational map `h`
with `q ∘ h = g`. Any inverse of `p` will do: both sides are compared at the generic point. -/
theorem IsBirationalMorphism.exists_isInverse_compHom_of_fromFunctionField {W X Z : Scheme.{u}}
    [IsIntegral W] [IsIntegral X] {p : W ⟶ X} (hp : IsBirationalMorphism p) {q : W ⟶ Z}
    {g : X.RationalMap Z} {θ : X.functionField →+* W.functionField} (hθb : Function.Bijective θ)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ X.fromSpecStalk (genericPoint X) =
      W.fromSpecStalk (genericPoint W) ≫ p)
    (hg : Spec.map (CommRingCat.ofHom θ) ≫ g.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ q) :
    ∃ h : X.RationalMap W, RationalMap.IsInverse p.toRationalMap h ∧ h.compHom q = g := by
  obtain ⟨h, hinv⟩ := hp.exists_isInverse
  refine ⟨h, hinv, Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  have : IsIso (CommRingCat.ofHom θ) := (ConcreteCategory.isIso_iff_bijective _).2 hθb
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom θ)), hg,
    Flips.RationalMap.fromFunctionField_compHom, ← Category.assoc,
    Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse' hinv θ
      (hθ.trans (Flips.RationalMap.fromFunctionField_hom p).symm)]

/-- Let `p' : W ⟶ X'` and `f : X' ⟶ X` be birational morphisms of integral schemes, with
`p' ≫ f` birational. If `p'` and `q : W ⟶ Z` resolve `g ∘ f` for a rational map `g : X ⤏ Z`, then
`p' ≫ f` and `q` resolve `g`. -/
theorem IsBirationalMorphism.exists_isInverse_compHom_comp {W X' X Z : Scheme.{u}} [IsIntegral W]
    [IsIntegral X'] [IsIntegral X] {p' : W ⟶ X'} {f : X' ⟶ X} [IsDominant f]
    (hp' : IsBirationalMorphism p') (hf : IsBirationalMorphism f)
    (hpf : IsBirationalMorphism (p' ≫ f)) {q : W ⟶ Z} {g : X.RationalMap Z}
    (hex : ∃ h : X'.RationalMap W, RationalMap.IsInverse p'.toRationalMap h ∧
      h.compHom q = f.toRationalMap.comp g) :
    ∃ h : X.RationalMap W, RationalMap.IsInverse (p' ≫ f).toRationalMap h ∧
      h.compHom q = g := by
  obtain ⟨h, hinv, hcomp⟩ := hex
  have := hp'.isDominant
  have key :=
    Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      (f.toRationalMap.comp g) p' q h hinv hcomp
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap_comp, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] at key
  refine hpf.exists_isInverse_compHom_of_fromFunctionField
    (hp'.functionFieldMap_bijective.comp hf.functionFieldMap_bijective) ?_ key
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, functionFieldMap_fromSpecStalk,
    ← Category.assoc, functionFieldMap_fromSpecStalk, Category.assoc]

end MMP.Mori
