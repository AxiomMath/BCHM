module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition

/-!
# Composites of finite or projective morphisms with projective morphisms

Let `g : X ⟶ Y` be a morphism that is finite or projective, and let `h : Y ⟶ S` be projective,
where `S` is quasi-compact and quasi-separated. Then `h ∘ g` is projective. A finite morphism is
projective [Stacks, Tag 0B3I], and over a quasi-compact quasi-separated base a composite of
projective morphisms is projective [Stacks, Tag 0C4P].

## Main results

* `isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective`: if `g` is finite or
  projective, `h` is projective and the base is quasi-compact and quasi-separated, then `g ≫ h`
  is projective.

## Implementation notes

The lemma is stated for arbitrary schemes over a base `S` with `CompactSpace S` and
`QuasiSeparatedSpace S`. These hypotheses hold for every scheme of finite type over a field, in
particular for a quasi-projective scheme over `ℂ`. Projectivity is `IsGrothendieckProjective`, the
projectivity of [Stacks, Tag 01W8].

## References

* [Stacks, Tag 0B3I]
* [Stacks, Tag 0C4P]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Composites of projective morphisms.** Let `g : X ⟶ Y` be finite or projective and
`h : Y ⟶ S` projective, with `S` quasi-compact and quasi-separated. Then `g ≫ h` is
projective. -/
@[mmp "lem_tzn1_qt_projective_composite"]
public theorem isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
    {X Y S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {g : X ⟶ Y} {h : Y ⟶ S}
    (hg : IsFinite g ∨ IsGrothendieckProjective g) (hh : IsGrothendieckProjective h) :
    IsGrothendieckProjective (g ≫ h) := by
  rcases hg with hg | hg
  · exact (Stacks.FiniteMorphismProjective.isProjective_of_isFinite g).comp hh
  · exact hg.comp hh

end MMP
