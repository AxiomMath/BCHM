module
public import MMP.AlgebraicGeometry.Modules.AssociatedPoints

/-!
# Finiteness of the associated points of a coherent sheaf

A coherent sheaf on a Noetherian scheme has only finitely many associated points.

## Main results

* `associatedPoints_finite`: the set of associated points of a coherent sheaf on a Noetherian
  scheme is finite.

## References

* [The Stacks Project, Tag 05AF](https://stacks.math.columbia.edu/tag/05AF)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Foundations

/-- A coherent sheaf on a Noetherian scheme has only finitely many associated points. -/
@[mmp "lem_nud_stacks_associated_points_finite"]
public theorem associatedPoints_finite {X : Scheme.{u}} [IsNoetherian X] (F : X.Modules)
    [F.IsCoherent] : (Stacks.Divisors.associatedPoints F).Finite :=
  finite_associatedPoints F

end MMP.Foundations
