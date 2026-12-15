module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Non-negativity of transformed divisors, used to compare stable base loci on a model with an
exceptional excess (`MMP/AlgebraicGeometry/MMP/Induction/StableBaseLocusExceptionalExcess.lean`).
-/

@[expose] public section

namespace MMP.StableBaseLocusExceptionalExcess

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





section Aux

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]



end Aux

theorem transformDivisor_nonneg'' {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {E : RDivisor W} (hE : 0 ≤ E) :
    0 ≤ RationalMap.transformDivisor (X := W) q.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hY hW hq P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

end MMP.StableBaseLocusExceptionalExcess
