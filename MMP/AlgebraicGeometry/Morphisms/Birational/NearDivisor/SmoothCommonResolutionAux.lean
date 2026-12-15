module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.MMP.Fourfold.Conductor.ExceptionalFamilyTriviality
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Morphisms.Birational.InverseCompHom
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
Helpers of card `lem_bsl_resolution_smooth_transform`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_resolution_smooth_transform` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_resolution_smooth_transform

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- The generic point of `A` lies over every dense open of `X`, for dominant `a : A ⟶ X`. -/
theorem genericPoint_mem_preimage {A X : Scheme.{0}} [IsIntegral A] [IsIntegral X]
    (a : A ⟶ X) [IsDominant a] {U : X.Opens} (hU : Dense (U : Set X)) :
    genericPoint A ∈ a ⁻¹ᵁ U := by
  change a _ ∈ U
  rw [map_genericPoint_of_isDominant]
  exact Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense hU


/-- Two morphisms from an open `U ∋ η_W` of an integral scheme to a separated scheme agree if
they agree on `Spec k(W)`. -/
theorem hom_eq_of_fromSpecStalkOfMem_eq {W Y : Scheme.{0}} [IsIntegral W]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (U : W.Opens) (hU : genericPoint W ∈ U)
    {f g : U.toScheme ⟶ Y}
    (H : U.fromSpecStalkOfMem (genericPoint W) hU ≫ f =
      U.fromSpecStalkOfMem (genericPoint W) hU ≫ g) : f = g := by
  have hd : Dense (U : Set W) := U.isOpen.dense ⟨_, hU⟩
  let P₁ : W.PartialMap Y := ⟨U, hd, f⟩
  let P₂ : W.PartialMap Y := ⟨U, hd, g⟩
  have heqv : P₁.equiv P₂ := Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq P₁ P₂ hU hU H
  have := (Scheme.PartialMap.equiv_iff_of_isSeparated_of_le (S := ⊤_ Scheme) (f := P₁) (g := P₂)
    hd le_rfl le_rfl).mp heqv
  rwa [Scheme.PartialMap.restrict_id_hom, Scheme.PartialMap.restrict_id_hom] at this

/-- If `q = φ ∘ p` at the generic point of `W`, then `q = g ∘ p` on `p⁻¹(dom g)` for every
representative `g` of `φ`. -/
theorem preimage_ι_comp_eq_of_specMap_fromFunctionField_eq {W X Y : Scheme.{0}}
    [IsIntegral W] [IsIntegral X] [IsSeparated (Y ↘ ⊤_ Scheme)] (a : W ⟶ X) [IsDominant a]
    (b : W ⟶ Y) (χ : X.RationalMap Y)
    (H : Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫ χ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ b)
    (g : X.PartialMap Y) (hg : g.toRationalMap = χ) :
    (a ⁻¹ᵁ g.domain).ι ≫ b = (a ∣_ g.domain) ≫ g.hom := by
  have hx : genericPoint X ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hA : genericPoint W ∈ a ⁻¹ᵁ g.domain := genericPoint_mem_preimage a g.dense_domain
  refine hom_eq_of_fromSpecStalkOfMem_eq _ hA ?_
  have c1 : Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫
      g.domain.fromSpecStalkOfMem (genericPoint X) hx =
      (a ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint W) hA ≫ (a ∣_ g.domain) := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact functionFieldMap_fromSpecStalk a
  rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc, ← c1,
    Category.assoc, ← Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hx,
    ← Scheme.RationalMap.fromFunctionField_toRationalMap, hg]
  exact H.symm


/-- If `q = φ ∘ p` at the generic point of `W`, then for every representative `g` of `φ` defined
at `x = p(w)`, `q(w) = g(x)`. -/
theorem apply_eq_hom_of_specMap_fromFunctionField_eq {W X Y : Scheme.{0}}
    [IsIntegral W] [IsIntegral X] [IsSeparated (Y ↘ ⊤_ Scheme)] {p : W ⟶ X} [IsDominant p]
    {q : W ⟶ Y} {φ : X.RationalMap Y}
    (H : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ q)
    (g : X.PartialMap Y) (hg : g.toRationalMap = φ) {w : W} {x : X} (hx : x ∈ g.domain)
    (hp : p w = x) : q w = g.hom ⟨x, hx⟩ := by
  let w' : (p ⁻¹ᵁ g.domain).toScheme := ⟨w, show p w ∈ g.domain from hp ▸ hx⟩
  calc q w = ((p ⁻¹ᵁ g.domain).ι ≫ q) w' := rfl
    _ = g.hom ((p ∣_ g.domain) w') := by
      rw [preimage_ι_comp_eq_of_specMap_fromFunctionField_eq p q φ H g hg]
      rfl
    _ = g.hom ⟨x, hx⟩ :=
      congrArg g.hom (Subtype.ext ((morphismRestrict_base_coe p g.domain w').trans hp))


/-- The map of function fields of a composite is the composite of the maps of function fields. -/
theorem specMap_functionFieldMap_comp {A B C : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    [IsIntegral C] (f : A ⟶ B) (g : B ⟶ C) [IsDominant f] [IsDominant g] :
    Spec.map (CommRingCat.ofHom (functionFieldMap (f ≫ g))) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
        Spec.map (CommRingCat.ofHom (functionFieldMap g)) := by
  rw [← cancel_mono (C.fromSpecStalk (genericPoint C)), Category.assoc,
    functionFieldMap_fromSpecStalk g, functionFieldMap_fromSpecStalk (f ≫ g),
    ← Category.assoc (Spec.map (CommRingCat.ofHom (functionFieldMap f))),
    functionFieldMap_fromSpecStalk f, Category.assoc]

/-- The generic point of the composite of a dominant morphism with a partial map. -/
theorem fromFunctionField_comp_toPartialMap {A B C : Scheme.{0}} [IsIntegral A]
    [IsIntegral B] (a : A ⟶ B) [IsDominant a] (g : B.PartialMap C)
    [IsDominant (Scheme.Hom.toPartialMap a).hom] :
    ((Scheme.Hom.toPartialMap a).comp g).fromFunctionField =
      Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫ g.fromFunctionField := by
  have hB : genericPoint B ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hD : genericPoint A ∈ ((Scheme.Hom.toPartialMap a).comp g).domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense
      ((Scheme.Hom.toPartialMap a).comp g).dense_domain
  rw [Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' _ hD,
    Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hB]
  have key : ((Scheme.Hom.toPartialMap a).comp g).domain.fromSpecStalkOfMem (genericPoint A) hD ≫
      ((Scheme.Hom.toPartialMap a).domain.ι.isoImage
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        (Scheme.Hom.toPartialMap a).hom ∣_ g.domain =
      Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫
        g.domain.fromSpecStalkOfMem (genericPoint B) hB := by
    rw [← cancel_mono g.domain.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [functionFieldMap_fromSpecStalk a]
    have e1 := Scheme.Hom.isoImage_inv_ι (Scheme.Hom.toPartialMap a).domain.ι
      ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)
    have hF : (Scheme.Hom.toPartialMap a).hom = (Scheme.Hom.toPartialMap a).domain.ι ≫ a := by
      simp [Scheme.Hom.toPartialMap_hom]; rfl
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    rw [morphismRestrict_ι]
    have e2 : (Scheme.Hom.isoImage (Scheme.Hom.toPartialMap a).domain.ι
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        (((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ (Scheme.Hom.toPartialMap a).hom) =
        ((Scheme.Hom.toPartialMap a).domain.ι ''ᵁ
          (Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ a := by
      refine (congrArg (fun m => (Scheme.Hom.isoImage (Scheme.Hom.toPartialMap a).domain.ι
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ m) hF).trans ?_
      simp only [← Category.assoc, e1]
    refine (congrArg (_ ≫ ·) e2).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ a) (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.hom) key).trans (Category.assoc _ _ _))


/-- A morphism from an integral scheme into `X` whose image lies in the image of a closed
immersion from an integral scheme factors through it. -/
theorem exists_lift_of_range_subset {S T X : Scheme.{0}} [IsIntegral S] [IsIntegral T]
    (j : S ⟶ X) [IsClosedImmersion j] (h : T ⟶ X) (hh : Set.range h ⊆ Set.range j) :
    ∃ g : T ⟶ S, g ≫ j = h := by
  refine ⟨IsClosedImmersion.lift j h ?_, IsClosedImmersion.lift_fac j h _⟩
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
    Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
  rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure]
  exact closure_mono hh

end Helpers_lem_bsl_resolution_smooth_transform
