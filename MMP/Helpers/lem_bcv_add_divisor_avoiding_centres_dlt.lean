module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
Helpers of card `lem_bcv_add_divisor_avoiding_centres_dlt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_add_divisor_avoiding_centres_dlt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_add_divisor_avoiding_centres_dlt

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

end Helpers_lem_bcv_add_divisor_avoiding_centres_dlt
