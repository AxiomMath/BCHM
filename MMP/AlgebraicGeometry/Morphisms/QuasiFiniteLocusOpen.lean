module
public import Mathlib
public import MMP.Attr

/-!
# The locus of points isolated in their fibre is open

For a morphism of schemes `g : Y ⟶ X` locally of finite type, the set of points `y : Y` that are
isolated in their topological fibre `g ⁻¹' {g y}` (with the subspace topology) is open in `Y`.
A point is isolated in its fibre exactly when `g` is quasi-finite at it, and the locus of points
at which `g` is quasi-finite is open.

## Main results

* `isOpen_setOf_isOpen_singleton_fiber`: the set of points isolated in their fibre is open.
-/

open AlgebraicGeometry

namespace MMP

universe u

/-- For a morphism of schemes `g : Y ⟶ X` locally of finite type, the set of points `y : Y`
isolated in their fibre `g ⁻¹' {g y}` is open in `Y`. -/
@[mmp "lem_bqp_stacks_quasi_finite_locus_open"]
public theorem isOpen_setOf_isOpen_singleton_fiber {X Y : Scheme.{u}} (g : Y ⟶ X)
    [LocallyOfFiniteType g] :
    IsOpen {y : Y | IsOpen ({⟨y, rfl⟩} : Set (g ⁻¹' {g y}))} := by
  have key : ∀ y : Y, IsOpen ({⟨y, rfl⟩} : Set (g ⁻¹' {g y})) ↔ g.QuasiFiniteAt y := by
    intro y
    have hx : g.fiberHomeo (g y) (g.asFiber y) = ⟨y, rfl⟩ :=
      (g.fiberHomeo (g y)).apply_symm_apply _
    rw [← hx, ← Set.image_singleton (f := ⇑(g.fiberHomeo (g y))),
      (g.fiberHomeo (g y)).isOpen_image,
      Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  simp_rw [key]
  exact g.isOpen_quasiFiniteAt

end MMP
