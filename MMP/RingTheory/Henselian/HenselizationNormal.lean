module
public import MMP.RingTheory.Henselian.HenselizationNormalDomain

/-!
# The henselization of a noetherian normal local domain

Let `R` be a noetherian local ring which is a normal domain, and let `Rʰ` be its henselization.
Then `Rʰ` is again a noetherian local normal domain: noetherianity passes to the henselization
(Stacks, Tag 06LJ), and so does being a normal domain (Stacks, Tag 06DI).

## Main results

* `IsHenselization.isNoetherianRing_and_isDomain_and_isIntegrallyClosed`: the henselization of a
  noetherian normal local domain is a noetherian normal domain.

## Implementation notes

* The henselization is any local `R`-algebra `Rʰ` with `IsLocalRing.IsHenselization R κ(R) Rʰ`,
  where `κ(R)` is the residue field of `R`: a henselian local ring, ind-étale over `R`, whose
  residue field is identified with that of `R` compatibly with `R → Rʰ`. Locality of `Rʰ` is
  part of this hypothesis, so the conclusion records only the remaining properties.
* A normal domain is `IsDomain ∧ IsIntegrallyClosed`.

## References

* [Stacks Project, Tags 06DI and 06LJ][stacks-project]
-/

namespace MMP.IsHenselization

/-- The henselization of a noetherian local ring which is a normal domain is a noetherian normal
domain (Stacks, Tags 06DI and 06LJ). -/
@[mmp "lem_tzn1_qt_henselization_normal"]
public theorem isNoetherianRing_and_isDomain_and_isIntegrallyClosed
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsIntegrallyClosed R]
    (Rh : Type*) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] :
    IsNoetherianRing Rh ∧ IsDomain Rh ∧ IsIntegrallyClosed Rh :=
  MMP.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization R Rh

end MMP.IsHenselization
