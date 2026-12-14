module

public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp

/-!
# Composites of rational maps with morphisms and with inverses

Let `f : X ⤏ Y` be a dominant rational map of schemes, with `X` preirreducible and `Y`
nonempty, so that the composite `f.comp g : X ⤏ Z` (Mathlib's `g ∘ f`) is defined for every
`g : Y ⤏ Z`. This file records three identities for such composites.

* Composition with a morphism `q : Z ⟶ T` is associative with `comp`:
  `q ∘ (g ∘ f) = (q ∘ g) ∘ f`.
* The rational map of a partial isomorphism `e : X ⇢ Y`, followed by that of its inverse, is the
  identity of `X`: on the source of `e` the composite is `e⁻¹ ∘ e = id`.
* A dominant rational self-map equal to the identity can be dropped from a composite. This is
  `Scheme.RationalMap.id_comp`, stated for a map which is only propositionally the identity; the
  instance `m.IsDominant` blocks rewriting `m` to `id` directly.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.comp_compHom`:
  `(f.comp g).compHom q = f.comp (g.compHom q)`.
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm_toRationalMap`: a partial
  isomorphism followed by its inverse is the identity rational map.
* `AlgebraicGeometry.Scheme.RationalMap.comp_eq_self_of_eq_id`: `m.comp c = c` when
  `m = RationalMap.id Y`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y Z T : Scheme.{u}}

/-- Postcomposing the composite `g ∘ f` of partial maps with a morphism `q` gives the composite of
`f` with `q ∘ g`. -/
private theorem Scheme.PartialMap.comp_compHom [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) (q : Z ⟶ T) :
    (f.comp g).compHom q = f.comp (g.compHom q) :=
  Scheme.PartialMap.ext _ _ rfl (by simp [Scheme.PartialMap.comp, Scheme.PartialMap.compHom])

/-- Postcomposing the composite `g ∘ f` of rational maps with a morphism `q` gives the composite
of `f` with `q ∘ g`. -/
theorem Scheme.RationalMap.comp_compHom [PreirreducibleSpace X] [Nonempty Y]
    (f : X.RationalMap Y) [f.IsDominant] (g : Y.RationalMap Z) (q : Z ⟶ T) :
    (f.comp g).compHom q = f.comp (g.compHom q) := by
  induction g using Quotient.inductionOn with | h g => ?_
  change (f.comp g.toRationalMap).compHom q = f.comp (g.toRationalMap.compHom q)
  rw [Scheme.RationalMap.comp_def, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.PartialMap.comp_compHom, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.RationalMap.comp_def]

/-- The rational map of a partial isomorphism `e : X ⇢ Y`, followed by that of its inverse, is the
identity of `X`: on the source of `e` it is `e⁻¹ ∘ e = id`. -/
theorem Scheme.PartialIso.toRationalMap_comp_symm_toRationalMap [PreirreducibleSpace X]
    [Nonempty Y] (e : X.PartialIso Y) [e.toRationalMap.IsDominant] :
    e.toRationalMap.comp e.symm.toRationalMap = Scheme.RationalMap.id X := by
  haveI := e.isDominant_toPartialMap_hom
  rw [Scheme.PartialMap.toRationalMap_comp_eq_of_lift e.toPartialMap e.symm.toPartialMap
    e.dense_source le_rfl e.iso.hom (by simp [Scheme.PartialIso.toPartialMap]; rfl)]
  change _ = (Scheme.PartialMap.id X).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.source, e.dense_source, le_rfl, le_top, ?_⟩
  simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id, Scheme.PartialIso.symm,
    Scheme.PartialIso.toPartialMap]
  exact (Scheme.homOfLE_ι _ _).symm

/-- A dominant rational self-map `m` of `Y` which equals the identity can be dropped from a
composite: `m.comp c = c`. -/
theorem Scheme.RationalMap.comp_eq_self_of_eq_id [IrreducibleSpace Y] {m : Y.RationalMap Y}
    [m.IsDominant] (c : Y.RationalMap Z) (hm : m = Scheme.RationalMap.id Y) : m.comp c = c := by
  subst hm
  exact Scheme.RationalMap.id_comp c

end AlgebraicGeometry
