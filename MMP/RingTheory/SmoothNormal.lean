module
public import MMP.Attr
public import StacksFrontier.RingTheory.Smooth.Normal

/-!
# Smooth algebras over normal rings are normal

Let `R → S` be a smooth ring map. If `R` is a normal ring, that is every localization of `R` at a
prime ideal is an integrally closed domain, then `S` is a normal ring.

## Main results

* `isNormalRing_of_smooth`: if `S` is a smooth `R`-algebra and `R` is normal, then `S` is normal.

## Implementation notes

Normality of a (not necessarily domain) commutative ring is `IsNormalRing`: every localization at
a prime ideal is an integrally closed domain. Smoothness of the ring map is `Algebra.Smooth R S`
(formally smooth and of finite presentation).

## References

* [Stacks Project, Tag 033C][stacks-project]
-/

namespace MMP

/-- A smooth algebra over a normal ring is a normal ring. -/
@[mmp "lem_tzn2_stacks_smooth_normal"]
public theorem isNormalRing_of_smooth (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] (hR : IsNormalRing R) : IsNormalRing S :=
  Algebra.isNormalRing_of_smooth R S hR

end MMP
