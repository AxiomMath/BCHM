module
public import MMP.Attr
public import MMP.RingTheory.DiscreteValuationRing.HeightOneLocalization

/-!
# Localizations of a noetherian integrally closed domain at height-one primes

The localization of a noetherian domain, integrally closed in its field of fractions, at a prime
ideal of height one is a discrete valuation ring.

## Main results

* `isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one`: the localization of a noetherian
  integrally closed domain at a height-one prime is a discrete valuation ring.
-/

namespace MMP.IsLocalization.AtPrime

/-- The localization of a noetherian integrally closed domain at a prime of height one is a
discrete valuation ring. -/
@[mmp "lem_tzn1_qt_height_one_dvr"]
public theorem isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one {R : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (𝔮 : Ideal R)
    [𝔮.IsPrime] (h𝔮 : 𝔮.height = 1) (R𝔮 : Type*) [CommRing R𝔮] [IsDomain R𝔮] [Algebra R R𝔮]
    [IsLocalization.AtPrime R𝔮 𝔮] : IsDiscreteValuationRing R𝔮 :=
  MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one 𝔮 h𝔮 R𝔮

end MMP.IsLocalization.AtPrime
