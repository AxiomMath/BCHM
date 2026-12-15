module

public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Function fields along birational maps, and rational maps over a base

A birational map `φ : X ⤏ Y` of integral schemes identifies the function fields: there is a ring
map `θ : k(Y) → k(X)` such that the point `Spec k(X) ⟶ Y` of `φ` at the generic point of `X` is
`Spec θ` followed by the canonical map `Spec k(Y) ⟶ Y`. Writing `φ` as an isomorphism `U ≅ V` of
dense opens, `θ` is the map of function fields of `U ⟶ V ⊆ Y` read through `k(X) ≅ k(U)`.

If `φ` is a rational map over a separated base `S`, any representative `g` of `φ` commutes with
the structure morphisms on its whole domain: `π_Y ∘ g` and `π_X` agree as rational maps, hence on
the domain of `g`, `S` being separated.

## Main results

* `MMP.Mori.RationalMap.IsBirational.exists_functionField_ringHom`: the ring map
  `θ : k(Y) → k(X)` induced by a birational map `X ⤏ Y`.
* `MMP.Flips.RationalMap.IsOver.hom_comp_eq`: a representative of a rational map over a
  separated base commutes with the structure morphisms on its domain.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RationalMap

open Helpers_lem_voc_sections_non_positive

/-- The identification `θ : k(Y) → k(X)` of function fields induced by a birational map: the
point `Spec k(X) ⟶ Y` of `φ` at the generic point of `X` is `Spec θ` followed by the canonical
map `Spec k(Y) ⟶ Y`. -/
theorem IsBirational.exists_functionField_ringHom {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] {φ : X.RationalMap Y} (hφ : IsBirational φ) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        φ.fromFunctionField := by
  obtain ⟨e, rfl⟩ := hφ
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_dense e.dense_source
  haveI : Nonempty e.source := ⟨⟨_, hx⟩⟩
  haveI : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have bX : Function.Bijective (functionFieldMap e.source.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨_, hx⟩, trivial⟩
  let ep := RingEquiv.ofBijective _ bX
  have hpq : (functionFieldMap e.source.ι).comp
      (ep.symm.toRingHom.comp (functionFieldMap (e.iso.hom ≫ e.target.ι))) =
      functionFieldMap (e.iso.hom ≫ e.target.ι) := RingHom.ext fun s => ep.apply_symm_apply _
  refine ⟨ep.symm.toRingHom.comp (functionFieldMap (e.iso.hom ≫ e.target.ι)), ?_⟩
  haveI : IsIso (CommRingCat.ofHom (functionFieldMap e.source.ι)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr bX
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap e.source.ι)) ≫
      e.source.fromSpecStalkOfMem (genericPoint X) hx =
        e.source.toScheme.fromSpecStalk (genericPoint e.source.toScheme) := by
    rw [← cancel_mono e.source.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk e.source.ι]
  have hφ : e.toRationalMap.fromFunctionField =
      e.source.fromSpecStalkOfMem (genericPoint X) hx ≫ e.iso.hom ≫ e.target.ι := by
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap, partialMap_fromFunctionField_eq' _ hx]
    rfl
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap e.source.ι))), hφ,
    ← Category.assoc, ← Category.assoc, hA, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hpq]
  exact functionFieldMap_fromSpecStalk _

end MMP.Mori.RationalMap

namespace MMP.Flips.RationalMap

/-- A representative `g` of a rational map over a separated base `S` commutes with the structure
morphisms on its whole domain: `π_Y ∘ g = π_X` on `dom g`. -/
theorem IsOver.hom_comp_eq {X Y S : Scheme.{u}} [IsReduced X] [S.IsSeparated] {πX : X ⟶ S}
    {πY : Y ⟶ S} (g : X.PartialMap Y) (hover : IsOver πX πY g.toRationalMap) :
    g.hom ≫ πY = g.domain.ι ≫ πX := by
  have h : (g.compHom πY).toRationalMap = πX.toPartialMap.toRationalMap := by
    rwa [Scheme.RationalMap.compHom_toRationalMap]
  exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h)

end MMP.Flips.RationalMap
