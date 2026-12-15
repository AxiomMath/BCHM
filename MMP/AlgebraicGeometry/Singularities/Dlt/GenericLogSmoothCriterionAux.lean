module

public import MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen

/-!
# Simple normal crossing divisors on open subschemes (deprecated names)

The results of this module live in `MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen`, which it
re-exports: `MMP.Intersection.reducedDivisor_restrictOpen` (taking reduced divisors commutes with
restriction to an open subscheme) and `MMP.Flips.isSNCDivisor_restrictOpen_of_forall_mem` (being
a simple normal crossing divisor is local). Only a deprecated alias for a former name remains here.
-/

public section

@[deprecated MMP.Intersection.reducedDivisor_restrictOpen (since := "2026-11-28")]
alias Helpers_lem_bcv_dlt_generic_log_smooth.reducedDivisor_restrictOpen :=
  MMP.Intersection.reducedDivisor_restrictOpen
