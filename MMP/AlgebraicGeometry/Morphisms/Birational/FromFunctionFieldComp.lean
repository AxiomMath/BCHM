module

public import Mathlib
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The function-field point of a composite rational map

For an irreducible scheme `X`, a rational map `f : X ⤏ Y` is determined by its restriction
`Spec k(X) ⟶ Y` to the generic point of `X`. If `f` is dominant, with `Y` integral, and
`φ : Spec k(X) ⟶ Spec k(Y)` lifts this point through the generic point `Spec k(Y) ⟶ Y`, then the
point `Spec k(X) ⟶ Z` of the composite `g ∘ f` is `φ` followed by the point `Spec k(Y) ⟶ Z` of
`g`. We also record that a normal variety is a separated scheme.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_comp`: the point `Spec k(X) ⟶ Z` of
  `f.comp g` is `φ ≫ g.fromFunctionField`.
* `MMP.Mori.IsNormalVariety.isSeparated`: a normal variety over a field is a separated scheme.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The partial-map form of `Scheme.RationalMap.fromFunctionField_comp`. -/
private theorem Scheme.PartialMap.fromFunctionField_comp {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    [IsIntegral Y] (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    (φ : AlgebraicGeometry.Spec X.functionField ⟶ AlgebraicGeometry.Spec Y.functionField)
    (hφ : φ ≫ Y.fromSpecStalk (genericPoint Y) = f.fromFunctionField) :
    (f.comp g).fromFunctionField = φ ≫ g.fromFunctionField := by
  have hA : genericPoint X ∈ f.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense f.dense_domain
  have hB : genericPoint Y ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hD : genericPoint X ∈ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense (f.comp g).dense_domain
  change (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
    (f.domain.ι.isoImage _).inv ≫ f.hom ∣_ g.domain ≫ g.hom =
      φ ≫ g.domain.fromSpecStalkOfMem (genericPoint Y) hB ≫ g.hom
  have hι : (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
      (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ (f.hom ⁻¹ᵁ g.domain).ι =
      f.domain.fromSpecStalkOfMem (genericPoint X) hA := by
    rw [← cancel_mono f.domain.ι, Category.assoc, Category.assoc, Hom.isoImage_inv_ι,
      Opens.fromSpecStalkOfMem_ι, Opens.fromSpecStalkOfMem_ι]
  have key : (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
      (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain =
      φ ≫ g.domain.fromSpecStalkOfMem (genericPoint Y) hB := by
    rw [← cancel_mono g.domain.ι]
    simp only [Category.assoc, morphismRestrict_ι, Opens.fromSpecStalkOfMem_ι, hφ]
    exact (Category.assoc _ _ _).symm.trans (hι =≫ f.hom)
  simpa only [Category.assoc] using key =≫ g.hom

/-- The point `Spec k(X) ⟶ Z` of a composite `g ∘ f` of rational maps, `f` dominant, is
`Spec k(X) ⟶ Spec k(Y) ⟶ Z` along `g`, for any lift `φ` of the point `Spec k(X) ⟶ Y` of `f`
through the generic point of `Y`. -/
theorem Scheme.RationalMap.fromFunctionField_comp {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    [IsIntegral Y] (f : X.RationalMap Y) [f.IsDominant] (g : Y.RationalMap Z)
    (φ : AlgebraicGeometry.Spec X.functionField ⟶ AlgebraicGeometry.Spec Y.functionField)
    (hφ : φ ≫ Y.fromSpecStalk (genericPoint Y) = f.fromFunctionField) :
    (f.comp g).fromFunctionField = φ ≫ g.fromFunctionField := by
  obtain ⟨g₀, rfl⟩ := g.exists_rep
  rw [RationalMap.comp_def, RationalMap.fromFunctionField_toRationalMap,
    RationalMap.fromFunctionField_toRationalMap]
  refine PartialMap.fromFunctionField_comp f.representative g₀ φ ?_
  rw [hφ, ← RationalMap.fromFunctionField_toRationalMap, f.toRationalMap_representative]

end AlgebraicGeometry

namespace MMP.Mori

open AlgebraicGeometry

universe u

/-- A normal variety over a field is a separated scheme. -/
theorem IsNormalVariety.isSeparated {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} (h : IsNormalVariety k s) : X.IsSeparated := by
  have := h.1
  exact ⟨by rw [← Limits.terminal.comp_from s]; infer_instance⟩

end MMP.Mori
