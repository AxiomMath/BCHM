module

public import MMP.Attr
public import MMP.RingTheory.RegularLocalRing.FlatRegularParameters

/-!
# Descent of regularity along flat local homomorphisms

Let `R` be a Noetherian local ring and `S` a regular local ring, and let `R → S` be a flat local
ring homomorphism. Then `R` is a regular local ring.

## Main results

* `isRegularLocalRing_of_flat_of_isLocalHom`: if `S` is regular and `R → S` is a flat local
  homomorphism from a Noetherian local ring `R`, then `R` is regular.

## References

* The Stacks Project, Tag 00OF
-/

namespace MMP

/-- If `R → S` is a flat local homomorphism of Noetherian local rings and `S` is regular, then
`R` is regular. -/
@[mmp "lem_tsr_lib_regular_flat_descent"]
public theorem isRegularLocalRing_of_flat_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra R S] [Module.Flat R S]
    [IsLocalHom (algebraMap R S)] [IsRegularLocalRing S] : IsRegularLocalRing R :=
  IsRegularLocalRing.of_flat_of_isLocalHom S

end MMP
