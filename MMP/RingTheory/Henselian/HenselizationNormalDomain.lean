module

public import MMP.Attr
public import StacksFrontier.RingTheory.Henselian.HenselizationMinimalPrimes

/-!
# The henselization of a noetherian normal local domain

Let `R` be a noetherian local ring which is a normal domain, and let `Rʰ` be its henselization.
Then `Rʰ` is again a noetherian normal domain: noetherianity passes to the henselization
(Stacks, Tag 06LJ) and so does being a normal domain (Stacks, Tag 06DI).

## Main results

* `isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization`: the henselization
  of a noetherian normal local domain is a noetherian normal domain.

## Implementation notes

* The henselization is any local `R`-algebra `Rʰ` with `IsLocalRing.IsHenselization R κ(R) Rʰ`,
  where `κ(R)` is the residue field of `R`: a henselian local ring, ind-étale over `R`, whose
  residue field is identified with that of `R` compatibly with `R → Rʰ`.
* A normal domain is `IsDomain ∧ IsIntegrallyClosed`.

## References

* [Stacks Project, Tag 06DI](https://stacks.math.columbia.edu/tag/06DI)
* [Stacks Project, Tag 06LJ](https://stacks.math.columbia.edu/tag/06LJ)
-/

open IsLocalRing

universe u v

namespace MMP

/-- A local ring has a strict henselization in its own universe, for any separable closure `κ` of
its residue field. -/
private theorem exists_isHenselization_of_sepClosure (A : Type u) [CommRing A] [IsLocalRing A]
    (κ : Type u) [Field κ] [Algebra (ResidueField A) κ] [IsSepClosure (ResidueField A) κ] :
    ∃ (H : Type u) (_ : CommRing H) (_ : IsLocalRing H) (_ : Algebra A H),
      IsHenselization A κ H := by
  obtain ⟨Rh, _, _, _, _, -, hind, -, hbij⟩ := IsLocalRing.exists_henselization A
  obtain ⟨Rsh, _, _, _, _, _, _, hhen, -, hind', -, e, he⟩ :=
    IsLocalRing.exists_strictHenselization A Rh hind hbij.2 κ
  exact ⟨Rsh, _, _, _, IsHenselization.of_ind_etale.{u, u, u} hhen hind' ⟨e, he⟩⟩

/-- The henselization of a noetherian local ring which is a normal domain is a noetherian normal
domain (Stacks, Tags 06DI and 06LJ). -/
@[mmp "lem_tzn1_cb_henselization_normal"]
public theorem isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsIntegrallyClosed R]
    (Rh : Type v) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] :
    IsNoetherianRing Rh ∧ IsDomain Rh ∧ IsIntegrallyClosed Rh := by
  refine ⟨IsLocalRing.isNoetherianRing_of_isHenselization (A := R) (B := Rh)
    (ResidueField R), ?_⟩
  let R' := ULift.{v} R
  let H' := ULift.{u} Rh
  let eR : R' ≃+* R := ULift.ringEquiv
  let eH : H' ≃+* Rh := ULift.ringEquiv
  let : IsLocalRing R' := eR.symm.isLocalRing
  let : IsLocalRing H' := eH.symm.isLocalRing
  let : Algebra R' H' := ((algebraMap R H').comp eR.toRingHom).toAlgebra
  let : Algebra (ResidueField R') (ResidueField R) :=
    ((ResidueField.mapEquiv eR).toRingHom).toAlgebra
  have h1 : IsHenselization R' (ResidueField R) H' :=
    Stacks.Henselization.Shared.isHenselization_ulift R (ResidueField R) Rh
  have h2 : IsHenselization R' (ResidueField R') H' := by
    obtain ⟨e, he⟩ := h1.exists_residueFieldEquiv
    exact ⟨h1.henselian, h1.ind_etale, ⟨(ResidueField.mapEquiv eR).trans e, he⟩⟩
  obtain ⟨Rsh, _, _, _, hsh⟩ := exists_isHenselization_of_sepClosure R'
    (SeparableClosure (ResidueField R'))
  have hNorm := (isNormalDomain_tfae_henselization_strictHenselization R' H' Rsh
    (SeparableClosure (ResidueField R'))).out 1 2
  obtain ⟨_, _⟩ := hNorm.mp
    ⟨eR.injective.isDomain eR.toRingHom, IsIntegrallyClosed.of_equiv eR.symm⟩
  exact ⟨eH.symm.injective.isDomain eH.symm.toRingHom, IsIntegrallyClosed.of_equiv eH⟩

end MMP
