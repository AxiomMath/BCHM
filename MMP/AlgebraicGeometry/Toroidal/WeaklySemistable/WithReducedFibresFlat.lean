module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Flat

/-!
# Weakly semistable morphisms with reduced fibres are flat

Let `T` be a scheme over a field `k` with an snc divisor `DT`, and let `h : V ⟶ T` be a morphism
that is weakly semistable with reduced fibres with respect to `DT`. Then `h` is flat.

## Main results

* `IsWeaklySemistableWithReducedFibres.flat`: a morphism weakly semistable with reduced fibres
  with respect to an snc divisor is flat.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- A morphism `h : V ⟶ T` that is weakly semistable with reduced fibres with respect to an snc
divisor `DT` on `T` is flat. -/
@[mmp "lem_tzn2_weakly_semistable_flat"]
public theorem IsWeaklySemistableWithReducedFibres.flat {k : Type u} [Field k]
    {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) : Flat h := by
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  exact hh.isWeaklySemistable.flat

end MMP

end
