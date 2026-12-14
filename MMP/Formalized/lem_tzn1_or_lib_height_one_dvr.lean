module
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.Submodule
public import MMP.Attr

/-!
# Localizations of normal noetherian domains at primes of height one

Every localization of a noetherian integrally closed domain $A$ at a prime ideal
$\mathfrak{p} \subset A$ of height one is a noetherian integrally closed local domain of Krull
dimension one, and so is a discrete valuation ring.

## Main results

* `isDiscreteValuationRing_of_height_eq_one`: a localization of a noetherian integrally closed
  domain at a prime ideal of height one is a discrete valuation ring.

## Implementation notes

`isDiscreteValuationRing_of_height_eq_one` expresses normality of a domain `A` by
`IsIntegrallyClosed A`, and takes as localization at a prime ideal `𝔭 : Ideal A` any `A`-algebra
`Aₘ` satisfying `IsLocalization.AtPrime Aₘ 𝔭`, for instance `Localization.AtPrime 𝔭`.
-/

namespace MMP.IsLocalization.AtPrime

/-- If `𝔭` is a prime ideal of height one in a noetherian integrally closed domain `A`, then any
localization `Aₘ` of `A` at `𝔭` is a discrete valuation ring. -/
@[mmp "lem_tzn1_or_lib_height_one_dvr"]
public theorem isDiscreteValuationRing_of_height_eq_one {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (𝔭 : Ideal A) [𝔭.IsPrime] (h𝔭 : 𝔭.height = 1)
    (Aₘ : Type*) [CommRing Aₘ] [IsDomain Aₘ] [Algebra A Aₘ] [IsLocalization.AtPrime Aₘ 𝔭] :
    IsDiscreteValuationRing Aₘ := by
  haveI : IsLocalRing Aₘ := IsLocalization.AtPrime.isLocalRing Aₘ 𝔭
  haveI : IsNoetherianRing Aₘ := IsLocalization.isNoetherianRing 𝔭.primeCompl Aₘ inferInstance
  have h1 : ringKrullDim Aₘ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 Aₘ, h𝔭]; rfl
  have : Ring.KrullDimLE 1 Aₘ := Ring.krullDimLE_iff.mpr h1.le
  have : IsIntegrallyClosed Aₘ :=
    isIntegrallyClosed_of_isLocalization Aₘ 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField Aₘ := by
    intro hf
    have := ringKrullDim_eq_zero_of_isField hf
    rw [h1] at this; exact absurd this (by decide)
  have key := (IsDiscreteValuationRing.TFAE Aₘ hnf).out 1 4
  refine key.mpr ⟨inferInstance, ⟨IsLocalRing.maximalIdeal _, ⟨fun h => hnf ?_, inferInstance⟩,
    fun P ⟨hP0, hP⟩ => ?_⟩⟩
  · exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr h
  · rcases Ring.krullDimLE_one_iff.mp inferInstance P hP with h | h
    · rw [IsDomain.minimalPrimes_eq_singleton_bot] at h; exact absurd h hP0
    · exact IsLocalRing.eq_maximalIdeal h

end MMP.IsLocalization.AtPrime
