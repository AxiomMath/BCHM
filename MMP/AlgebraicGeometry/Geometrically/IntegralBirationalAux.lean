module

public import Mathlib
public import MMP.Attr

/-!
Preimages of dense sets under generalizing maps, used to show that geometric integrality is a
birational property (`MMP/AlgebraicGeometry/Geometrically/IntegralBirational.lean`).
-/

@[expose] public section

namespace MMP.GeometricIntegralityBirational

universe u

open CategoryTheory Limits
open Topology





/-- The preimage of a nonempty open set under a generalizing map to a space with a generic point
is dense. -/
theorem dense_preimage_of_generalizing {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] {f : P → Y} (hf : GeneralizingMap f) {ξ : Y}
    (hξ : IsGenericPoint ξ Set.univ) {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense (f ⁻¹' U) := by
  intro x
  rw [mem_closure_iff]
  intro V hV hxV
  have hξU : ξ ∈ U := (hξ.mem_open_set_iff hU).2 (by simpa using hne)
  obtain ⟨x', hx', hfx'⟩ := hf (hξ.specializes (Set.mem_univ (f x)))
  exact ⟨x', hx'.mem_open hV hxV, by simpa [hfx'] using hξU⟩




end MMP.GeometricIntegralityBirational
