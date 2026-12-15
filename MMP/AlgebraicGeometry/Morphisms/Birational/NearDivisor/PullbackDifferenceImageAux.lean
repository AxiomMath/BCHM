module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorGenericPoint
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma

/-!
Rational maps of isomorphisms and their inverses, used for the image of a difference of pullbacks.
Used in `MMP/AlgebraicGeometry/Morphisms/Birational/NearDivisor/PullbackDifferenceImage.lean`.
-/

@[expose] public section

namespace MMP.PullbackDifferenceImage

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Aux



open MMP.Flips in

theorem toRationalMap_ofIso_aux {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

theorem symm_ofIso_aux {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]






end Aux

end MMP.PullbackDifferenceImage
