module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Bertini.ReducedGeneralMember

/-!
# The geometrically reduced locus of a flat proper morphism is open

Let `f : X ⟶ Y` be a flat, proper morphism locally of finite presentation. Then the set of
points `y : Y` whose fibre `X_y ⟶ Spec κ(y)` is geometrically reduced is open in `Y`.

## Main results

* `isOpen_setOf_geometricallyReduced_fiberToSpecResidueField`: the locus of points of `Y` with
  geometrically reduced fibre is open.

## Implementation notes

Stacks Project, Tag 0C0E assumes `f` of finite presentation, i.e. locally of finite presentation,
quasi-compact and quasi-separated. A proper morphism is quasi-compact and separated, hence
quasi-separated, so only `LocallyOfFinitePresentation f` is assumed here. The fibre over `y` is
`f.fiberToSpecResidueField y : f.fiber y ⟶ Spec κ(y)`.

## References

* [Stacks Project, Tag 0C0E](https://stacks.math.columbia.edu/tag/0C0E)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Stacks Project, Tag 0C0E.** For a flat proper morphism `f : X ⟶ Y` locally of finite
presentation, the set of `y : Y` whose fibre is geometrically reduced over `κ(y)` is open. -/
@[mmp "lem_tzn2_stacks_reduced_fibres_open"]
public theorem isOpen_setOf_geometricallyReduced_fiberToSpecResidueField {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [IsProper f] [LocallyOfFinitePresentation f] :
    IsOpen {y : Y | GeometricallyReduced (f.fiberToSpecResidueField y)} :=
  isOpen_geometricallyReduced_fiber f ⟨inferInstance, inferInstance, inferInstance⟩

end MMP
