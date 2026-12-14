module
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import MMP.Attr

/-!
# Flat morphisms preserve generic points of irreducible components

Let `g : Z ⟶ S` be a flat morphism of schemes and `z ∈ Z` the generic point of an irreducible
component of `Z`. Then `g z` is the generic point of an irreducible component of `S`.

A point of a scheme is the generic point of an irreducible component exactly when it has no
proper generalization. Flat morphisms are generalizing (`AlgebraicGeometry.Flat.generalizingMap`):
any generalization `s ⤳ g z` lifts to a generalization `z' ⤳ z` with `g z' = s`. As `z` has no
proper generalization, `z' ⤳ z` forces `s ⤳ g z` to be an inseparability, so `g z` has no proper
generalization either.

## Main results

* `Flat.mapsTo_genericPoints`: a flat morphism of schemes maps `genericPoints Z` into
  `genericPoints S`.

## Implementation notes

No finiteness hypothesis is imposed on `Z` or `S`. The set of generic points of irreducible
components of a scheme `X` is `genericPoints X`, the set of points `x` with
`closure {x} ∈ irreducibleComponents X`.

## References

* The Stacks Project, [Tag 03HV](https://stacks.math.columbia.edu/tag/03HV)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Flat morphisms preserve generic points of irreducible components.** If `g : Z ⟶ S` is flat
and `z` is the generic point of an irreducible component of `Z`, then `g z` is the generic point
of an irreducible component of `S`. -/
@[mmp "lem_msp_stacks_flat_generic_points"]
public theorem Flat.mapsTo_genericPoints {Z S : Scheme.{u}} (g : Z ⟶ S) [Flat g] :
    Set.MapsTo g (genericPoints Z) (genericPoints S) := by
  intro z hz
  have hz' : closure {z} ∈ irreducibleComponents Z := hz
  show closure {g z} ∈ irreducibleComponents S
  refine ⟨isIrreducible_singleton.closure, fun T hT hxT => ?_⟩
  have hg := hT.isGenericPoint_genericPoint_closure
  have hξ : hT.genericPoint ⤳ g z := by
    rw [specializes_iff_mem_closure]
    rw [hg.def]
    exact subset_closure (hxT (subset_closure rfl))
  obtain ⟨ξ', hξ', hξeq⟩ := (Flat.generalizingMap g) hξ
  have h1 : z ⤳ ξ' := specializes_iff_mem_closure.mpr
    (hz'.2 isIrreducible_singleton.closure hξ'.closure_subset (subset_closure rfl))
  have h2 : g z ⤳ hT.genericPoint := hξeq ▸ h1.map g.continuous
  calc T ⊆ closure T := subset_closure
    _ = closure {hT.genericPoint} := hg.def.symm
    _ ⊆ closure {g z} := h2.closure_subset

end MMP
