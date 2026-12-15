module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The main component of a base change along a birational morphism

Let `g : Z ⟶ B` be a dominant morphism of varieties and `β : B' ⟶ B` a birational morphism of
varieties, with `η'` the generic point of `B'`. The *main component* of `Z ×_B B'` is the
closure of the fibre of the second projection `Z ×_B B' ⟶ B'` over `η'`, with its reduced
induced closed subscheme structure.

## Main definitions

* `genericFiberMainComponent g β`: the vanishing ideal sheaf on `pullback g β` of the closure
  of `(pullback.snd g β) ⁻¹' {genericPoint B'}`; the main component is its closed subscheme
  `(genericFiberMainComponent g β).subscheme`, with inclusion
  `(genericFiberMainComponent g β).subschemeι`.

## Implementation notes

A closed subscheme is recorded, as in Mathlib, by its ideal sheaf: the reduced structure on a
closed set `T` is the quotient by `Scheme.IdealSheafData.vanishingIdeal T`. The fibre over
`η'` is taken as a subset of the underlying space of `Z ×_B B'`; it is the range of the
inclusion `(pullback.snd g β).fiberι (genericPoint B')` of the scheme-theoretic fibre. The
definition only needs `B'` to be irreducible, so that `η'` exists; that `Z`, `B`, `B'` are
varieties, that `g` is dominant and that `β` is birational are needed only for the properties
of the main component.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component of a base change.** For morphisms of schemes `g : Z ⟶ B` and
`β : B' ⟶ B` with `B'` irreducible, the main component of `Z ×_B B'` is the closure of the
fibre of the projection `Z ×_B B' ⟶ B'` over the generic point of `B'`, with its reduced
structure. It is recorded by its ideal sheaf, the vanishing ideal of that closure; the main
component itself is `(genericFiberMainComponent g β).subscheme`. -/
@[mmp "def_tzn1_main_component"]
public noncomputable def genericFiberMainComponent {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) [IrreducibleSpace B'] : (pullback g β).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ((pullback.snd g β).base ⁻¹' {genericPoint B'}))

end MMP

end
