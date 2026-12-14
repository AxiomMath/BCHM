module
public import Mathlib
public import MMP.Attr

/-!
# Krull's principal ideal theorem, in the form used for divisors

Let `R` be a Noetherian ring, `f ∈ R`, and `𝔭` a prime ideal minimal over `fR`. Then the
height of `𝔭` equals the Krull dimension of the localization `R_𝔭`, and it is at most `1`
(Krull's Hauptidealsatz). If moreover `f` is a non-zero-divisor (for instance `R` is a domain
and `f ≠ 0`), then `dim R_𝔭 = 1`.

## Main results

* `Ideal.ringKrullDim_atPrime_eq_height_le_one_of_mem_minimalPrimes`: `dim R_𝔭 = ht 𝔭 ≤ 1`, with
  equality `dim R_𝔭 = 1` when `f` is a non-zero-divisor.

## Implementation notes

The source assumes `R` is a domain and `f ≠ 0` for the last assertion; we assume only that `f`
is a non-zero-divisor, which is implied by those hypotheses. The ring `R_𝔭` is
`Localization.AtPrime 𝔭`; primality of `𝔭` follows from minimality and is not a separate
hypothesis.

## References

* [Stacks Project, Tag 00KV](https://stacks.math.columbia.edu/tag/00KV)
-/

namespace Ideal

/-- **Krull's principal ideal theorem.** If `R` is Noetherian and `𝔭` is a prime minimal over
`fR`, then `dim R_𝔭 = ht 𝔭 ≤ 1`, and `dim R_𝔭 = 1` when `f` is a non-zero-divisor. -/
@[mmp "lem_tsr_lib_krull_height"]
public theorem ringKrullDim_atPrime_eq_height_le_one_of_mem_minimalPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R] {f : R} {p : Ideal R}
    (hp : p ∈ (span {f}).minimalPrimes) :
    letI := hp.1.1
    ringKrullDim (Localization.AtPrime p) = p.height ∧ p.height ≤ 1 ∧
      (f ∈ nonZeroDivisors R → ringKrullDim (Localization.AtPrime p) = 1) := by
  letI := hp.1.1
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  have hle : p.height ≤ 1 := height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  refine ⟨hdim, hle, fun hf => ?_⟩
  rw [hdim]
  have hge : 1 ≤ p.height :=
    (one_le_height_span_singleton_of_mem_nonZeroDivisors hf).trans (height_mono hp.1.2)
  rw [le_antisymm hle hge]
  rfl

end Ideal
