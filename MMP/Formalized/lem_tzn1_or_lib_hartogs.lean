module
public import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical

/-!
# A Noetherian normal domain is the intersection of its height-one localizations

Let `A` be a Noetherian integrally closed domain with fraction field `K`. Inside `K`, the ring
`A` is the intersection of the localizations `A_𝔭` over the primes `𝔭` of height one. This is the
algebraic form of Hartogs' extension principle: a rational function regular in codimension one
is regular.

## Main results

* `iInf_localization_height_eq_one_eq_bot`: `⋂_{ht 𝔭 = 1} A_𝔭 = A` inside `K`.

## Implementation notes

The localization `A_𝔭` is realised inside `K` as `Localization.subalgebra.ofField`, an
`A`-subalgebra of `K`, so the intersection is an infimum of `A`-subalgebras, and `A` itself is
the bottom subalgebra `⊥`.

## References

* The Stacks Project, Tag 031T: <https://stacks.math.columbia.edu/tag/031T>
-/

namespace MMP

/-- A Noetherian integrally closed domain `A` is, inside its fraction field `K`, the
intersection of its localizations `A_𝔭` at the primes `𝔭` of height one. -/
@[mmp "lem_tzn1_or_lib_hartogs"]
public theorem iInf_localization_height_eq_one_eq_bot
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    (⨅ 𝔭 : PrimeSpectrum A, ⨅ _ : 𝔭.asIdeal.height = 1,
      Localization.subalgebra.ofField K _ 𝔭.asIdeal.primeCompl_le_nonZeroDivisors) = ⊥ :=
  Threefold.iInf_localization_height_eq_one_eq_bot K

end MMP
