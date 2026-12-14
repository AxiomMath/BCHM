module

public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Two-out-of-three for birational morphisms, and restricting integral divisors

A dominant morphism `g : Y ⟶ Z` of integral schemes, locally of finite type, is a birational
morphism as soon as `g^* : k(Z) → k(Y)` is bijective: the stalk map of `g` at the generic point of
`Y` is then an isomorphism, and `g` restricts to an isomorphism between dense opens. In particular,
if `f : X ⟶ Y` and `f ≫ g` are birational morphisms of integral schemes then so is `g`, since
`f^* ∘ g^* = (f ≫ g)^*` is bijective and `f^*` is injective.

Restricting a divisor to an open subscheme `U ⊆ X` keeps the coefficients of the prime divisors
meeting `U`, so it commutes with any change of coefficients, in particular with regarding an
integral divisor as a real one.

## Main results

* `MMP.Mori.IsBirationalMorphism.of_bijective_functionFieldMap`: a dominant morphism of integral
  schemes, locally of finite type and bijective on function fields, is a birational morphism.
* `MMP.Mori.IsBirationalMorphism.of_comp`: if `f` and `f ≫ g` are birational morphisms of
  integral schemes and `g` is locally of finite type, then `g` is a birational morphism.
* `MMP.Mori.DivisorWithCoeffs.restrictOpen_mapCoeffs`: restriction to an open subscheme commutes
  with changing the coefficients.
* `MMP.Mori.DivisorWithCoeffs.restrictOpen_toRDivisor`: `(D : RDivisor X)|_U = (D|_U : RDivisor U)`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- A dominant morphism `g` of integral schemes, locally of finite type and inducing a bijection
`g^* : k(Z) → k(Y)` of function fields, is a birational morphism: the stalk map of `g` at the
generic point of `Y` is an isomorphism, so `g` is an isomorphism between dense opens. -/
theorem IsBirationalMorphism.of_bijective_functionFieldMap {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Z] (g : Y ⟶ Z) [IsDominant g] [LocallyOfFiniteType g]
    (hbij : Function.Bijective (functionFieldMap g)) : IsBirationalMorphism g := by
  have hb : IsBirational g := by
    refine ⟨?_, ?_⟩
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton]
      rintro x rfl
      haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
        rw [map_genericPoint_of_isDominant]; infer_instance
      exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- **Two-out-of-three for birational morphisms.** If `f : X ⟶ Y` and `f ≫ g` are birational
morphisms of integral schemes and `g : Y ⟶ Z` is locally of finite type, then `g` is a birational
morphism: `g^*` is onto `k(Y)` since `f^* ∘ g^* = (f ≫ g)^*` is onto and `f^*` is injective. -/
theorem IsBirationalMorphism.of_comp {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] {f : X ⟶ Y} {g : Y ⟶ Z} [LocallyOfFiniteType g]
    (hf : IsBirationalMorphism f) (hfg : IsBirationalMorphism (f ≫ g)) :
    IsBirationalMorphism g := by
  haveI := hf.isDominant
  haveI := hfg.isDominant
  haveI : IsDominant g := IsDominant.of_comp f g
  refine of_bijective_functionFieldMap g ⟨(functionFieldMap g).injective, fun t => ?_⟩
  obtain ⟨z, hz⟩ := hfg.functionFieldMap_bijective.2 (functionFieldMap f t)
  refine ⟨z, hf.functionFieldMap_bijective.1 ?_⟩
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, hz]

namespace DivisorWithCoeffs

/-- Restriction to an open subscheme commutes with changing the coefficients along a map
`f : R → S` with `f 0 = 0`. -/
theorem restrictOpen_mapCoeffs {R S : Type*} [Zero R] [Zero S] {X : Scheme.{u}} (U : X.Opens)
    (f : R → S) (hf : f 0 = 0) (D : DivisorWithCoeffs R X) :
    (D.mapCoeffs f hf).restrictOpen U = (D.restrictOpen U).mapCoeffs f hf := by
  ext P
  simp [coeff_restrictOpen, coeff_mapCoeffs]

/-- Restriction to an open subscheme commutes with regarding an integral divisor as a real
divisor. -/
theorem restrictOpen_toRDivisor {X : Scheme.{u}} (U : X.Opens) (D : Divisor X) :
    (Divisor.toRDivisor D).restrictOpen U = Divisor.toRDivisor (D.restrictOpen U) :=
  restrictOpen_mapCoeffs U _ (map_zero _) D

end DivisorWithCoeffs

end MMP.Mori
