module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence

/-!
Proper divisors over a variety, used to show that non-positive birational contractions preserve klt
singularities (`MMP/AlgebraicGeometry/MMP/MinimalModel/NonPositiveContractionKlt.lean`).
-/

@[expose] public section

namespace MMP.NonPositiveContractionKlt

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open MMP.Mori MMP.Flips
variable {k : Type u} [Field k] {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]






/-- A divisor over `W` for one structure morphism is a divisor over `W` for an equal one, with the
same valuation. -/
theorem exists_properDivisorOver_of_eq_aux {W : Scheme.{u}} [IsIntegral W]
    {sW sW' : W ⟶ Spec (.of k)} (h : sW = sW') (D : ProperDivisorOver k sW) :
    ∃ D' : ProperDivisorOver k sW', D'.valuation = D.valuation := by
  subst h
  exact ⟨D, rfl⟩

end MMP.NonPositiveContractionKlt
