module
public import MMP.Attr
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import StacksFrontier.RingTheory.AdicCompletion.QuotientCompletionMap

/-!
# The completion of a Noetherian local ring

Let `(A, 𝔪)` be a Noetherian local ring and `Â` its `𝔪`-adic completion. Then `Â` is a
Noetherian local ring and `A → Â` is a flat local homomorphism.

## Main results

* `isNoetherianRing_isLocalRing_flat_isLocalHom_adicCompletion`: the `𝔪`-adic completion `Â` of
  a Noetherian local ring `A` is a Noetherian local ring, and `A → Â` is flat and local.

## Implementation notes

The completion `Â` is `AdicCompletion (IsLocalRing.maximalIdeal A) A`.

## References

* [Stacks Project, Tag 00MB](https://stacks.math.columbia.edu/tag/00MB)
-/

open IsLocalRing

namespace MMP

/-- **The completion of a Noetherian local ring.** For a Noetherian local ring `A`, the
completion `Â = AdicCompletion (maximalIdeal A) A` is a Noetherian local ring and
`algebraMap A Â` is a flat local homomorphism. -/
@[mmp "lem_tzn1_or_lib_completion_flat"]
public theorem isNoetherianRing_isLocalRing_flat_isLocalHom_adicCompletion (A : Type*) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] :
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsLocalRing (AdicCompletion (maximalIdeal A) A) ∧
      Module.Flat A (AdicCompletion (maximalIdeal A) A) ∧
      IsLocalHom (algebraMap A (AdicCompletion (maximalIdeal A) A)) :=
  ⟨isNoetherianRing_adicCompletion A, inferInstance, inferInstance, inferInstance⟩

end MMP
