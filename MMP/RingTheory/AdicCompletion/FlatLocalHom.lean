module

public import MMP.Attr
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

/-!
# Completion of a flat local homomorphism is flat

For a flat local homomorphism `f : A →+* A'` of Noetherian local rings, the induced ring
homomorphism between the adic completions of `A` and `A'` at their maximal ideals is flat.

## Main results

* `flat_adicCompletionMap_of_flat`: for a flat local homomorphism `f : A →+* A'` of Noetherian
  local rings, the induced map
  `AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal A') A'` is flat.

## Implementation notes

The completion of a local ring `A` is `AdicCompletion (maximalIdeal A) A`, and the induced map
on completions is built from the reductions of `f` modulo the powers of the maximal ideals.
Flatness of a ring homomorphism is `RingHom.Flat`.

## References

* The Stacks Project, Tag 0C4G
-/

open IsLocalRing

namespace MMP

/-- If `f : A →+* A'` is a flat local homomorphism of Noetherian local rings, then the induced
homomorphism between the adic completions at the maximal ideals is flat. -/
@[mmp "lem_tzn1_or_lib_completion_flat_map"]
public theorem flat_adicCompletionMap_of_flat {A A' : Type*} [CommRing A] [CommRing A']
    [IsLocalRing A] [IsLocalRing A'] [IsNoetherianRing A] [IsNoetherianRing A']
    (f : A →+* A') [IsLocalHom f] (hf : f.Flat) :
    (adicCompletionMap f (maximalIdeal A) (maximalIdeal A') (map_maximalIdeal_le f)).Flat :=
  (adicCompletionMap_flat_iff f).mpr hf

end MMP
