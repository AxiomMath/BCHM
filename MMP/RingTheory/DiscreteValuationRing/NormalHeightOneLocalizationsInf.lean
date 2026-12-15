module
public import MMP.RingTheory.DiscreteValuationRing.NormalDomainHeightOneIntersection

/-!
# A noetherian normal domain is the intersection of its height-one localizations

Let `R` be a noetherian integrally closed domain with fraction field `K`. Inside `K`, the ring
`R` is the intersection of the localizations `R_𝔮` over the prime ideals `𝔮` of height one.

## Main results

* `IsIntegrallyClosed.iInf_localization_height_eq_one_eq_bot`: `⋂_{ht 𝔮 = 1} R_𝔮 = R` inside
  `K`.

## Implementation notes

The localization `R_𝔮` is realised inside `K` as `Localization.subalgebra.ofField`, an
`R`-subalgebra of `K`; the intersection is an infimum of `R`-subalgebras and `R` itself is the
bottom subalgebra `⊥`. A normal domain is a domain with `IsIntegrallyClosed`.

## References

* The Stacks Project, Tag 031T: <https://stacks.math.columbia.edu/tag/031T>
-/

namespace MMP.IsIntegrallyClosed

/-- A noetherian integrally closed domain `R` is, inside its fraction field `K`, the
intersection of its localizations `R_𝔮` at the prime ideals `𝔮` of height one. -/
@[mmp "lem_tzn1_qt_normal_height_one"]
public theorem iInf_localization_height_eq_one_eq_bot
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    (⨅ 𝔮 : PrimeSpectrum R, ⨅ _ : 𝔮.asIdeal.height = 1,
      Localization.subalgebra.ofField K _ 𝔮.asIdeal.primeCompl_le_nonZeroDivisors) = ⊥ :=
  MMP.iInf_localization_height_eq_one_eq_bot K

end MMP.IsIntegrallyClosed
