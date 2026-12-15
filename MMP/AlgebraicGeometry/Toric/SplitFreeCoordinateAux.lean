module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.BoundaryValuationsAux

/-!
Helpers of card `lem_tzn1_qt_monoid_split`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_monoid_split` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_monoid_split

universe u

open AlgebraicGeometry TopologicalSpace




section aux

open Helpers_lem_tzn1_qt_toric_valuations in





/-- The prime ideal of an irreducible closed subset is that of its generic point. -/
lemma exists_generic (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q)))) :
    ∃ z : PrimeSpectrum (AddMonoidAlgebra k Q), closure {z} = (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
      z.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  obtain ⟨z, hz⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
  refine ⟨z, hz.def, ?_⟩
  rw [← hz.def]
  exact ((PrimeSpectrum.vanishingIdeal_closure _).trans
    (PrimeSpectrum.vanishingIdeal_singleton (R := AddMonoidAlgebra k Q) z)).symm

/-- In the localization at a prime, the order of an element of the ring vanishes iff the element
is outside the prime. -/
lemma ord_algebraMap_eq_zero_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (r : R) :
    Ring.ord (Localization.AtPrime P) (algebraMap R (Localization.AtPrime P) r) = 0 ↔ r ∉ P := by
  constructor
  · intro h
    have hu : IsUnit (algebraMap R (Localization.AtPrime P) r) := by
      by_contra hn
      unfold Ring.ord at h
      rw [Module.length_eq_zero_iff] at h
      haveI := h
      exact hn (by
        rw [← Ideal.span_singleton_eq_top]
        exact (Ideal.Quotient.subsingleton_iff).1 inferInstance)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P r).1 hu
  · intro h
    exact Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ P r).2 h)

lemma of'_nsmul {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (n : ℕ) (a : Q) :
    AddMonoidAlgebra.of' k Q (n • a) = AddMonoidAlgebra.of' k Q a ^ n := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [succ_nsmul, Helpers_lem_tzn1_qt_toric_valuations.of'_add, ih, pow_succ]

lemma ord_of'_nsmul {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsDomain (AddMonoidAlgebra k Q)]
    (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (n : ℕ) (a : Q) :
    Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k Q (n • a))) =
      n * Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k Q a)) := by
  have hne : algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k Q a) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).2 (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero a)
  rw [of'_nsmul, map_pow, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hne), nsmul_eq_mul]

end aux

end Helpers_lem_tzn1_qt_monoid_split
