module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The main component of a base change

Let `f : X ⟶ B` and `π : B' ⟶ B` be morphisms of schemes and `Z ⊆ B` a closed subset, and write
`U = B ∖ Z`. The preimage of `U` under the structure morphism `X ×_B B' ⟶ B` is the open subscheme
`f⁻¹(U) ×_U π⁻¹(U)` of `X ×_B B'`. The *main component* of `X ×_B B'` with respect to `Z` is the
closure of `f⁻¹(U) ×_U π⁻¹(U)` in `X ×_B B'`, with the reduced induced closed subscheme structure.
When `X` is a variety, `f` is dominant, `Z ≠ B` and `π` is an isomorphism over `U`, the open
subscheme `f⁻¹(U) ×_U π⁻¹(U)` is isomorphic to the nonempty open subscheme `f⁻¹(U)` of `X`, so the
main component of `X ×_B B'` with respect to `Z` is an integral closed subscheme of `X ×_B B'`
birational to `X`.

## Main definitions

* `mainComponent f π Z`: the vanishing ideal sheaf on `pullback f π` of the closure of
  `(pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl`. The main component of `X ×_B B'` with respect to `Z` is the
  closed subscheme `(mainComponent f π Z).subscheme`, with inclusion
  `(mainComponent f π Z).subschemeι`.

## Implementation notes

A closed subscheme of a scheme `Y` is recorded by an ideal sheaf `Y.IdealSheafData`: the reduced
induced structure on a closed subset `T ⊆ Y` is the quotient by
`Scheme.IdealSheafData.vanishingIdeal T`. The open subset `f⁻¹(B ∖ Z) ×_{B ∖ Z} π⁻¹(B ∖ Z)` of
`X ×_B B'` is written as `(pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl`, the preimage of `Z.compl` under the
structure morphism `pullback.fst f π ≫ f : X ×_B B' ⟶ B`. `mainComponent` is defined without any
hypotheses on `X`, `B`, `f`, `π` or `Z`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component of a base change.** For morphisms of schemes `f : X ⟶ B`, `π : B' ⟶ B`
and a closed subset `Z ⊆ B`, the main component of `X ×_B B'` with respect to `Z` is the closure of
the open subset `f⁻¹(B ∖ Z) ×_{B ∖ Z} π⁻¹(B ∖ Z)` in `X ×_B B'`, with the reduced induced closed
subscheme structure. The ideal sheaf `mainComponent f π Z` is the vanishing ideal of the closure of
`(pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl` in `pullback f π`, and the main component is
`(mainComponent f π Z).subscheme`. -/
@[mmp "def_tsr_ak_main_component"]
public noncomputable def mainComponent {X B B' : Scheme.{u}} (f : X ⟶ B) (π : B' ⟶ B)
    (Z : TopologicalSpace.Closeds B) : (pullback f π).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure (SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl)))

end MMP

end
