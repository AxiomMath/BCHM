module

public import MMP.AlgebraicGeometry.Morphisms.GenericallyFinite
public import MMP.AlgebraicGeometry.Morphisms.FiniteFunctionField

/-!
# Finite morphisms give finite extensions of function fields

Let `f : Y ⟶ X` be a finite dominant (for instance finite surjective) morphism of integral
schemes. Then the function field `k(Y)` is a finite extension of `k(X)`, the extension being the
pull-back of rational functions `f^* : k(X) → k(Y)`.

## Main results

* `Mori.finite_functionField_of_isFinite`: `k(Y)` is a finite `k(X)`-module through `f^*`.

## Implementation notes

The result is usually stated for a finite surjective morphism of varieties over a field `k`. It
is stated here for a finite dominant morphism of integral schemes: no base field, finiteness of
type or separatedness is needed, and a surjective morphism is dominant, so the classical form is
the special case obtained by instance search. The extension `k(X) → k(Y)` is
`Mori.functionFieldMapAlgebra`, the algebra structure of `AlgebraicGeometry.functionFieldMap`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **A finite morphism gives a finite extension of function fields.** If `f : Y ⟶ X` is a finite
dominant (e.g. finite surjective) morphism of integral schemes, then `k(Y)` is a finite extension
of `k(X)` through the pull-back `f^* : k(X) → k(Y)`. -/
@[mmp "lem_bfd_finite_function_field_extension"]
public theorem finite_functionField_of_isFinite {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    letI := functionFieldMapAlgebra f
    Module.Finite X.functionField Y.functionField := by
  convert MMP.moduleFinite_functionField_of_isFinite f using 3
  exact congrArg RingHom.toAlgebra (dominantFunctionFieldMap_eq_functionFieldMap f).symm

end MMP.Mori
