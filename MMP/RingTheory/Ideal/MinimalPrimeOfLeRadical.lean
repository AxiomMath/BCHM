module
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import MMP.Attr

/-!
# A non-unit whose radical contains an ideal lies in a minimal prime of that ideal

Let `R` be a noetherian domain, `𝔡 ⊆ R` a nonzero ideal and `g ∈ R` a non-unit with
`𝔡 ⊆ √(g R)`. Then `g` lies in some minimal prime of `𝔡`.

The proof: a minimal prime `𝔓` of `g R` has height `1` by Krull's principal ideal theorem, and
`𝔡 ⊆ √(g R) ⊆ 𝔓`, so `𝔓` contains a minimal prime `𝔮` of `𝔡`. Since `R` is a domain and
`𝔡 ≠ 0`, the prime `𝔮` is nonzero, hence `𝔮 = 𝔓 ∋ g`.

## Main results

* `Ideal.exists_mem_minimalPrimes_of_le_radical_span_singleton`: if `𝔡 ≠ ⊥`, `g` is not a unit
  and `𝔡 ≤ √(span {g})`, then `g ∈ 𝔮` for some `𝔮 ∈ 𝔡.minimalPrimes`.

## Implementation notes

* Abramovich–Karu state this for a noetherian local domain and `g ∈ 𝔪_R` nonzero. Locality is
  not used, so `R` is an arbitrary noetherian domain and `g ∈ 𝔪_R` is weakened to `¬ IsUnit g`.
  The hypothesis `g ≠ 0` is omitted: it follows from `𝔡 ≠ ⊥` and `𝔡 ≤ √(g R)`, since
  `√0 = 0` in a domain.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

namespace Ideal

/-- **A non-unit lies in a minimal prime of an ideal contained in its radical.** In a noetherian
domain `R`, if `𝔡` is a nonzero ideal and `g` a non-unit with `𝔡 ≤ √(g R)`, then `g` lies in some
minimal prime of `𝔡`. -/
@[mmp "lem_tzn1_qt_monomial_in_branch"]
public theorem exists_mem_minimalPrimes_of_le_radical_span_singleton {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsDomain R] {𝔡 : Ideal R} (h𝔡 : 𝔡 ≠ ⊥) {g : R} (hg : ¬IsUnit g)
    (h𝔡g : 𝔡 ≤ (span {g}).radical) : ∃ 𝔮 ∈ 𝔡.minimalPrimes, g ∈ 𝔮 := by
  have hspan : span {g} ≠ ⊤ := by
    rwa [Ne, span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hspan
  haveI : P.IsPrime := hP.1.1
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have hrad : 𝔡 ≤ P := h𝔡g.trans ((Ideal.IsPrime.radical_le_iff inferInstance).2 hP.1.2)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hrad
  haveI : Q.IsPrime := hQ.1.1
  refine ⟨Q, hQ, ?_⟩
  have hQP' : Q = P := by
    by_contra hne
    have hlt : Q < P := lt_of_le_of_ne hQP hne
    have hQbot : (⊥ : Ideal R) < Q := by
      refine bot_lt_iff_ne_bot.2 fun h => h𝔡 ?_
      exact le_bot_iff.1 (h ▸ hQ.1.2)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hQbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h3 : (1 : ℕ∞) ≤ Q.height := by
      refine le_trans ?_ h1
      simp
    have : (2 : ℕ∞) ≤ P.height := by
      refine le_trans ?_ h2
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ Q.height + 1 := by gcongr
    have := this.trans hPh
    exact absurd this (by norm_num)
  subst hQP'
  exact hP.1.2 (subset_span rfl)

end Ideal
