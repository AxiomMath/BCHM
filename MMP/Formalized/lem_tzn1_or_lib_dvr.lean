module
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import MMP.Attr
public import StacksFrontier.RingTheory.KrullAkizuki.DominatingDimOne
public import StacksFrontier.RingTheory.KrullAkizuki.IntermediateRingNoetherian

/-!
# Discrete valuation rings dominating a Noetherian local domain

Let `A` be a Noetherian local domain with maximal ideal `𝔪`, which is not a field, and let `K`
be its fraction field. Then there is a discrete valuation ring `R` of `K`, with maximal ideal
`𝔪_R`, dominating `A`: `A ⊆ R` and `𝔪 = 𝔪_R ∩ A`.

## Main results

* `exists_isDiscreteValuationRing_range_le_valuationSubring`: a Noetherian local domain which
  is not a field is dominated by a discrete valuation ring of its fraction field.

## Implementation notes

The discrete valuation ring is a `ValuationSubring K`, so `R ⊆ K` and `Frac R = K` hold
automatically. Domination is the order of `LocalSubring K`:
`LocalSubring.range (algebraMap A K) ≤ R.toLocalSubring` says that `A ⊆ R` and that the
inclusion is a local homomorphism. Since `𝔪` is maximal, this is `𝔪 = 𝔪_R ∩ A`.

## References

* [The Stacks Project, Tags 00PH, 00P8, 00PG][stacks-project]
-/

namespace MMP

/-- A Noetherian local domain `A` which is not a field is dominated by a discrete valuation ring
`R` of its fraction field `K`: `A ⊆ R` and the inclusion is local, that is, `𝔪_A = 𝔪_R ∩ A`. -/
@[mmp "lem_tzn1_or_lib_dvr"]
public theorem exists_isDiscreteValuationRing_range_le_valuationSubring
    (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (hA : ¬ IsField A) :
    ∃ R : ValuationSubring K, IsDiscreteValuationRing R ∧
      LocalSubring.range (algebraMap A K) ≤ R.toLocalSubring := by
  obtain ⟨R', hle, hR'n, hdim, -⟩ := exists_localSubring_isNoetherian_ringKrullDim_eq_one A K hA
  obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring R'
  have hAR' : (algebraMap A K).range ≤ R'.toSubring := (LocalSubring.le_def.mp hle).choose
  have hR'V : R'.toSubring ≤ V.toSubring := (LocalSubring.le_def.mp hV).choose
  have : IsFractionRing R'.toSubring K :=
    inferInstanceAs (IsFractionRing
      ({ R'.toSubring with algebraMap_mem' := fun a => hAR' ⟨a, rfl⟩ } : Subalgebra A K) K)
  have hVn : IsNoetherianRing V.toSubring :=
    krull_akizuki R'.toSubring K K hdim V.toSubring (by rintro _ ⟨r, rfl⟩; exact hR'V r.2)
  have : IsNoetherianRing V := hVn
  have hnf : ¬ IsField V := by
    intro hfield
    have hm : IsLocalRing.maximalIdeal A ≠ ⊥ := by
      rwa [Ne, ← IsLocalRing.isField_iff_maximalIdeal_eq]
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have hlt := valuation_lt_one_of_mem_maximalIdeal A K V (le_trans hle hV) a ha
    have hmem : algebraMap A K a ∈ V := hR'V (hAR' ⟨a, rfl⟩)
    have hmax := (ValuationSubring.valuation_lt_one_iff V ⟨_, hmem⟩).mpr hlt
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield, Ideal.mem_bot] at hmax
    exact ha0 (IsFractionRing.injective A K (by simpa using congrArg Subtype.val hmax))
  refine ⟨V, ?_, le_trans hle hV⟩
  have hval : ValuationRing V := inferInstance
  exact ((IsDiscreteValuationRing.TFAE V hnf).out 1 2).mpr hval

end MMP
