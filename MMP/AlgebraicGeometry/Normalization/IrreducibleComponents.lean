module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField

/-!
# The normalization and the irreducible components

Let `X` be a scheme and `ν : Xᵛ ⟶ X` its normalization `AlgebraicGeometry.Scheme.normalization`,
the relative normalization of `X` in the disjoint union of the spectra of the residue fields at
the generic points of its irreducible components. Then `ν` maps the generic points of the
irreducible components of `Xᵛ` bijectively onto the generic points of the irreducible components
of `X`.

## Main results

* `bijOn_normalization_genericPoints`: `ν` restricts to a bijection
  `genericPoints Xᵛ → genericPoints X`.

## Implementation notes

The Stacks Project assumes `X` noetherian. The normalization is defined, and the statement holds,
as soon as every quasi-compact open of `X` has finitely many irreducible components; the statement
takes a proof `hX` of this as an argument, which every locally noetherian scheme admits.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace MMP

/-- A point specializing to a generic point of an irreducible component is that point. -/
private theorem eq_of_specializes_of_mem_genericPoints {α : Type*} [TopologicalSpace α]
    [T0Space α] {x y : α} (hy : y ∈ genericPoints α) (h : x ⤳ y) : x = y := by
  have h1 : closure {y} ⊆ closure {x} :=
    closure_minimal (by simpa using specializes_iff_mem_closure.1 h) isClosed_closure
  have h2 : closure {x} ⊆ closure {y} := hy.2 isIrreducible_singleton.closure h1
  exact (h.antisymm (specializes_iff_mem_closure.2 (by simpa using h2 (subset_closure rfl)))).eq

/-- Every irreducible component of `X` is the closure of the image of the generic point of the
normalization of the corresponding reduced component. -/
private theorem closure_comp_eq (X : Scheme.{u})
    (Z : irreducibleComponents X)
    (hZ : ∀ U : (X.reducedComponent Z).Opens, IsCompact (U : Set (X.reducedComponent Z)) →
      (irreducibleComponents U).Finite) :
    closure (singleton (((X.reducedComponent Z).normalization hZ ≫ X.reducedComponentι Z)
      (genericPoint ((X.reducedComponent Z).normalizationScheme hZ))) : Set X) =
        (Z : Set X) := by
  have hrange := X.range_reducedComponentι Z
  have hclosed : IsClosed (Z : Set X) := isClosed_of_mem_irreducibleComponents _ Z.2
  refine Set.Subset.antisymm (closure_minimal ?_ hclosed) fun x hx => ?_
  · rw [Set.singleton_subset_iff, ← hrange]
    exact ⟨_, rfl⟩
  · rw [← hrange] at hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := (Scheme.surjective_normalization _ hZ).surj a
    exact specializes_iff_mem_closure.1
      ((genericPoint_specializes b).map (Scheme.Hom.continuous _))

/-- The normalization `ν : Xᵛ ⟶ X` maps the generic points of the irreducible components of `Xᵛ`
bijectively onto the generic points of the irreducible components of `X`. -/
@[mmp "lem_tzn1_qt_normalization_components"]
public theorem bijOn_normalization_genericPoints (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    Set.BijOn (X.normalization hX) (genericPoints (X.normalizationScheme hX))
      (genericPoints X) := by
  refine ⟨fun z hz => Scheme.normalization_mem_genericPoints X hX hz, ?_, ?_⟩
  · obtain ⟨e, he⟩ := X.exists_iso_normalizationScheme_sigma_reducedComponent hX
    let N : irreducibleComponents X → Scheme.{u} := fun Z =>
      (X.reducedComponent Z).normalizationScheme (X.finite_irreducibleComponents_reducedComponent Z)
    have hν : ∀ Z : irreducibleComponents X,
        X.normalization hX ((Sigma.ι N Z ≫ e.hom) (genericPoint (N Z))) =
          ((X.reducedComponent Z).normalization (X.finite_irreducibleComponents_reducedComponent Z)
            ≫ X.reducedComponentι Z) (genericPoint (N Z)) := by
      intro Z
      rw [← Scheme.Hom.comp_apply, Category.assoc, he, Sigma.ι_desc]
    have key : ∀ z ∈ genericPoints (X.normalizationScheme hX), ∃ Z : irreducibleComponents X,
        z = (Sigma.ι N Z ≫ e.hom) (genericPoint (N Z)) := by
      intro z hz
      obtain ⟨⟨Z, w⟩, hw⟩ := (sigmaMk N).surjective (e.inv z)
      have hzw : z = (Sigma.ι N Z ≫ e.hom) w := by
        rw [Scheme.Hom.comp_apply]
        have h2 : e.hom (sigmaMk N ⟨Z, w⟩) = z := by
          rw [hw, ← Scheme.Hom.comp_apply, e.inv_hom_id]
          rfl
        rw [← h2, sigmaMk_mk]
      refine ⟨Z, ?_⟩
      refine (eq_of_specializes_of_mem_genericPoints hz ?_).symm
      rw [hzw]
      exact (genericPoint_specializes w).map (Scheme.Hom.continuous _)
    intro z1 hz1 z2 hz2 h
    obtain ⟨Z1, rfl⟩ := key z1 hz1
    obtain ⟨Z2, rfl⟩ := key z2 hz2
    rw [hν, hν] at h
    have hc : (Z1 : Set X) = Z2 :=
      calc (Z1 : Set X) = _ :=
            (closure_comp_eq X Z1 (X.finite_irreducibleComponents_reducedComponent Z1)).symm
        _ = _ := congrArg (fun p => closure (singleton p : Set X)) h
        _ = Z2 := closure_comp_eq X Z2 (X.finite_irreducibleComponents_reducedComponent Z2)
    obtain rfl : Z1 = Z2 := Subtype.ext hc
    rfl
  · intro η hη
    obtain ⟨z, hz⟩ := (Scheme.surjective_normalization X hX).surj η
    obtain ⟨C, hC, hzC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton (x := z)).closure
    have hCclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    obtain ⟨c, hg⟩ := QuasiSober.sober hC.1 hCclosed
    have hmem : c ∈ genericPoints (X.normalizationScheme hX) := by
      show closure ({c} : Set (X.normalizationScheme hX)) ∈
        irreducibleComponents (X.normalizationScheme hX)
      rw [hg.def]; exact hC
    refine ⟨c, hmem, ?_⟩
    refine eq_of_specializes_of_mem_genericPoints hη ?_
    rw [← hz]
    refine Specializes.map ?_ (Scheme.Hom.continuous _)
    exact specializes_iff_mem_closure.2 (hg.def ▸ hzC (subset_closure rfl))

end MMP
