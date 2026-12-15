module
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Generic points of components of preimages under flat morphisms

Let `h : X ⟶ Y` be a flat morphism of schemes (for instance a smooth one, via
`AlgebraicGeometry.instFlatOfSmooth`), `Z ⊆ Y` an irreducible closed subset with generic point
`η`, and `Z'` an irreducible component of `h⁻¹(Z)` with generic point `ζ`. Then `h(ζ) = η`.

Flat morphisms are generalizing (`AlgebraicGeometry.Flat.generalizingMap`). Since `h(ζ) ∈ Z`,
the point `η` generalizes `h(ζ)`, so it lifts to a generalization `ζ'` of `ζ` with `h(ζ') = η`.
The closure of `ζ'` is an irreducible subset of `h⁻¹(Z)` containing `Z'`, hence equal to `Z'` by
maximality; so `ζ'` and `ζ` specialize to each other, and `h(ζ) = h(ζ') = η` because `Y` is `T₀`.

## Main results

* `Flat.apply_eq_of_isGenericPoint_of_maximal`: a flat morphism maps the generic point of an
  irreducible component of `h⁻¹(Z)` to the generic point of `Z`.

## Implementation notes

* Only flatness of `h` is assumed, with no finiteness hypotheses; this covers smooth morphisms,
  which are flat.
* An irreducible closed subset of `Y` is given as a set `Z` with generic point `η`
  (`IsGenericPoint η Z`, i.e. `Z = closure {η}`), and `h⁻¹(Z)` is its set-theoretic preimage.
  An irreducible component of `h⁻¹(Z)` is a maximal irreducible subset of it.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **A flat morphism maps generic points of components of a preimage to the generic point.**
Let `h : X ⟶ Y` be flat (e.g. smooth), `Z ⊆ Y` with generic point `η`, and `Z'` an irreducible
component of `h⁻¹(Z)` with generic point `ζ`. Then `h(ζ) = η`. -/
@[mmp "lem_tsr_ak_smooth_pullback_generic_point"]
public theorem Flat.apply_eq_of_isGenericPoint_of_maximal {X Y : Scheme.{u}} (h : X ⟶ Y)
    [Flat h] {Z : Set Y} {η : Y} (hη : IsGenericPoint η Z) {Z' : Set X}
    (hZ' : Maximal (fun W => IsIrreducible W ∧ W ⊆ h.base ⁻¹' Z) Z') {ζ : X}
    (hζ : IsGenericPoint ζ Z') : h.base ζ = η := by
  have hζZ : ζ ∈ Z' := hζ.mem
  have h1 : h.base ζ ∈ Z := hZ'.1.2 hζZ
  have h2 : η ⤳ h.base ζ := by
    rw [specializes_iff_mem_closure, hη.def]; exact h1
  obtain ⟨ζ', hζ'1, hζ'2⟩ := (Flat.generalizingMap h) h2
  have hcl : closure {ζ'} ≤ Z' := by
    apply hZ'.2
    · refine ⟨isIrreducible_singleton.closure, ?_⟩
      intro w hw
      change h.base w ∈ Z
      rw [← hη.def, ← hζ'2]
      have : h.base w ∈ closure (h.base '' {ζ'}) :=
        map_mem_closure h.base.hom.continuous hw (Set.mapsTo_image _ _)
      simpa using this
    · rw [← hζ.def]
      exact closure_minimal (by simpa using specializes_iff_mem_closure.mp hζ'1) isClosed_closure
  have h3 : ζ ⤳ ζ' := by
    have : ζ' ∈ Z' := hcl (subset_closure rfl)
    rw [← hζ.def] at this
    exact specializes_iff_mem_closure.mpr this
  have h4 : Inseparable ζ' ζ := (inseparable_iff_specializes_and).mpr ⟨hζ'1, h3⟩
  have h5 : Inseparable (h.base ζ') (h.base ζ) := h4.map h.base.hom.continuous
  rw [hζ'2] at h5
  exact h5.eq.symm

end MMP
