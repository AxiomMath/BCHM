module
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent

/-!
# The main component of a dominant base change

Let `f : X ⟶ B` and `a : B₁ ⟶ B` be dominant morphisms of varieties, $\eta_1$ the generic point
of `B₁` and `pullback.snd f a : pullback f a ⟶ B₁` the second projection. The *main component* of
`pullback f a` is the closure of the fibre of `pullback.snd f a` over $\eta_1$, with its reduced
induced closed subscheme structure.

## Main definitions

* `baseChangeMainComponent f a`: the vanishing ideal sheaf on `pullback f a` of the closure of
  `(pullback.snd f a) ⁻¹' {genericPoint B₁}`; the main component is its closed subscheme
  `(baseChangeMainComponent f a).subscheme`, with inclusion
  `(baseChangeMainComponent f a).subschemeι`.

## Implementation notes

The construction is literally that of `genericFiberMainComponent`, the main component of a base
change along a birational morphism: neither the closure of the generic fibre nor its reduced
structure uses that the base change is birational rather than merely dominant. So
`baseChangeMainComponent` is a transparent abbreviation of it, and the whole API of
`genericFiberMainComponent` applies. A closed subscheme is recorded, as in Mathlib, by its ideal
sheaf (`Scheme.IdealSheafData.vanishingIdeal` of the closed set). Only the irreducibility of `B₁`
is assumed, so that $\eta_1$ exists; the hypotheses that the schemes are varieties over `ℂ` and
that `f` and `a` are dominant are needed only for the properties of the main component.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- For morphisms of schemes `f : X ⟶ B` and `a : B₁ ⟶ B` with `B₁` irreducible, the ideal sheaf
on `pullback f a` of the closure of the fibre of `pullback.snd f a` over `genericPoint B₁`. Its
closed subscheme `(baseChangeMainComponent f a).subscheme`, the main component, is this closure
with its reduced structure. This is `genericFiberMainComponent f a`. -/
@[mmp "def_tzn2_main_component"]
public noncomputable abbrev baseChangeMainComponent {X B B₁ : Scheme.{u}} (f : X ⟶ B)
    (a : B₁ ⟶ B) [IrreducibleSpace B₁] : (pullback f a).IdealSheafData :=
  genericFiberMainComponent f a

end MMP

end
