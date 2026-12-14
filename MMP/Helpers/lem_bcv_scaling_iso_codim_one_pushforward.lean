module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics

/-!
Helpers of card `lem_bcv_scaling_iso_codim_one_pushforward`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_iso_codim_one_pushforward` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_iso_codim_one_pushforward

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace




/-- Every nonempty open subset of a scheme contains a point of coheight zero (the generic point
of an irreducible component). -/
lemma exists_coheight_eq_zero_mem {X : Scheme.{u}} {V : Set X} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ z ∈ V, Order.coheight z = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hηx : η ⤳ x :=
    specializes_iff_mem_closure.mpr (by rw [hη.def]; exact mem_irreducibleComponent)
  refine ⟨η, hηx.mem_open hV hx, Order.coheight_eq_zero.mpr fun b hb => ?_⟩
  have hb' : b ⤳ η := Scheme.le_iff_specializes.mp hb
  have hmax := irreducibleComponent_mem_irreducibleComponents x
  have hsub : irreducibleComponent x ⊆ closure {b} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hb'))
      isClosed_closure
  have hirr : IsIrreducible (closure ({b} : Set X)) := isIrreducible_singleton.closure
  have h1 : closure ({b} : Set X) ⊆ irreducibleComponent x := hmax.2 hirr hsub
  refine Scheme.le_iff_specializes.mpr ?_
  rw [specializes_iff_mem_closure, hη.def]
  exact h1 (subset_closure rfl)

/-- The codimension of the closure of a point is its coheight. -/
lemma codimension_closureSingleton_eq {X : Scheme.{u}} (z : X) :
    codimension (IrreducibleCloseds.closureSingleton z) = Order.coheight z := by
  rw [codimension_eq_coheight, show IrreducibleCloseds.closureSingleton z =
    (irreducibleSetEquivPoints (α := X)).symm z from rfl, Order.coheight_orderIso]




end Helpers_lem_bcv_scaling_iso_codim_one_pushforward
