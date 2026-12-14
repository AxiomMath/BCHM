module

public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Function fields of open subschemes

Let `X` be an integral scheme and `U ⊆ X` an open subscheme containing the generic point. The
inclusion `ι : U ⟶ X` is dominant, and a morphism `f : U ⟶ Y` to an integral scheme `Y` induces
the map of function fields `f^* : K(Y) → K(U)`. A ring map `θ : K(Y) → K(X)` describes "`f` seen
from `X`" when `Spec K(X) ⟶ Spec K(Y) ⟶ Y` is the generic point of `U` followed by `f`; this file
shows that `θ` is then `f^*` read through `ι^* : K(X) ≅ K(U)`.

## Main results

* `AlgebraicGeometry.Opens.isDominant_ι_of_nonempty`: the inclusion of a nonempty open subscheme
  of an irreducible scheme is dominant.
* `AlgebraicGeometry.functionFieldMap_ι_comp_eq`: if `Spec θ` followed by the generic point of `Y`
  is the generic point of `U` followed by `f`, then `ι^* ∘ θ = f^*`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The inclusion of a nonempty open subscheme of an irreducible scheme is dominant. -/
theorem Opens.isDominant_ι_of_nonempty {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens)
    [Nonempty U] : IsDominant U.ι :=
  Opens.isDominant_ι (U.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))

/-- Let `U ⊆ X` be an open subscheme of an integral scheme containing its generic point, with
inclusion `ι`, and `f : U ⟶ Y` a dominant morphism to an integral scheme. If a ring map
`θ : K(Y) → K(X)` makes `Spec K(X) ⟶ Spec K(Y) ⟶ Y` equal to `Spec K(X) ⟶ U ⟶ Y`, then
`ι^* ∘ θ = f^*` as maps `K(Y) → K(U)`. -/
theorem functionFieldMap_ι_comp_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (θ : Y.functionField →+* X.functionField) (U : X.Opens) (hx : genericPoint X ∈ U)
    (f : U.toScheme ⟶ Y) [IsIntegral U.toScheme] [IsDominant U.ι] [IsDominant f]
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      U.fromSpecStalkOfMem (genericPoint X) hx ≫ f) :
    (functionFieldMap U.ι).comp θ = functionFieldMap f := by
  have hU : Spec.map (CommRingCat.ofHom (functionFieldMap U.ι)) ≫
      U.fromSpecStalkOfMem (genericPoint X) hx = U.toScheme.fromSpecStalk (genericPoint U) := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk U.ι]
  have key : Spec.map (CommRingCat.ofHom ((functionFieldMap U.ι).comp θ)) ≫
      Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫ Y.fromSpecStalk (genericPoint Y) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hθ, ← Category.assoc, hU,
      functionFieldMap_fromSpecStalk f]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp key))

end AlgebraicGeometry
