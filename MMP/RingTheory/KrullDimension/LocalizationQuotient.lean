module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.KrullDimension.HeightAddCoheight

/-!
# Krull dimension of localizations and quotients of finitely generated domains

For a domain `S` of finite type over a field `k` and a prime ideal `𝔮` of `S`, the Krull dimension
of the localization of `S` at `𝔮` plus the Krull dimension of `S ⧸ 𝔮` is the Krull dimension of
`S`. Equivalently, the height and the coheight of `𝔮` as a point of `PrimeSpectrum S` add up to
`ringKrullDim S`.

## Main results

* `ringKrullDim_localization_add_ringKrullDim_quotient`: for a localization `A` of `S` at `𝔮`,
  `ringKrullDim A + ringKrullDim (S ⧸ 𝔮) = ringKrullDim S`.

## References

* [Stacks Project, Tag 00OS](https://stacks.math.columbia.edu/tag/00OS)
-/

open Order

namespace MMP

/-- For a domain `S` of finite type over a field `k`, a prime `𝔮` of `S` and a localization `A` of
`S` at `𝔮`, the Krull dimensions are related by
`ringKrullDim A + ringKrullDim (S ⧸ 𝔮) = ringKrullDim S`. -/
@[mmp "lem_tsr_lib_dimension_formula"]
public theorem ringKrullDim_localization_add_ringKrullDim_quotient (k : Type*) [Field k]
    {S : Type*} [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S]
    (𝔮 : Ideal S) [𝔮.IsPrime] (A : Type*) [CommRing A] [Algebra S A]
    [IsLocalization.AtPrime A 𝔮] :
    ringKrullDim A + ringKrullDim (S ⧸ 𝔮) = ringKrullDim S := by
  set p : PrimeSpectrum S := ⟨𝔮, inferInstance⟩
  have h₁ : ringKrullDim A = ((height p : ℕ∞) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮 A,
      ← PrimeSpectrum.height_eq_orderHeight p]
  have h₂ : ringKrullDim (S ⧸ 𝔮) = ((coheight p : ℕ∞) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    congr 2
  rw [h₁, h₂, ← WithBot.coe_add]
  refine le_antisymm ?_ (ringKrullDim_le_height_add_coheight k S p)
  change _ ≤ krullDim (PrimeSpectrum S)
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a : PrimeSpectrum S ↦ height a + coheight a) p)

end MMP
