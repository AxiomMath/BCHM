module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
Restriction of a divisor to an open set missing its support, used to show that adding a
divisor avoiding the non-klt centres keeps a pair dlt (`AddDivisorAvoidingCentresDlt.lean`).
-/

@[expose] public section

namespace MMP.AvoidingCentresDlt

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





section Restriction

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]



/-- On an open set missing `Supp H`, the restriction of `H` is zero. -/
theorem restrictOpen_eq_zero_of_forall_notMem_supp {H : RDivisor X} (U : X.Opens)
    (hH : ∀ x ∈ U, x ∉ H.supp) : DivisorWithCoeffs.restrictOpen U H = 0 := by
  refine DivisorWithCoeffs.ext' fun W => ?_
  rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_restrictOpen]
  by_contra hne
  have hmem := DivisorWithCoeffs.support_subset_supp hne
    (MMP.Flips.primeDivisor_genericPoint_mem_support
      (OpenWeilRestriction.primeDivisorMap U.ι W))
  refine hH _ W.genericPoint.2 ?_
  have e := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W
  exact (congrArg (· ∈ (H.supp : Set X)) e).mp hmem


end Restriction

end MMP.AvoidingCentresDlt
