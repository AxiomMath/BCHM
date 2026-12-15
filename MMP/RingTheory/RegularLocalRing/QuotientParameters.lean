module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SNC

/-!
# Quotients of regular local rings by parameters

Let `R` be a regular local ring and `z : Fin n → R` a regular system of parameters of `R`. For any
finite set `s` of indices, the quotient `R ⧸ Ideal.span (z '' s)` is a regular local ring of Krull
dimension `n - s.card`; in particular it is a domain.

## Main results

* `IsRegularSystemOfParameters.isRegularLocalRing_quotient_span_image`: the quotient
  `R ⧸ Ideal.span (z '' s)` is a regular local domain of Krull dimension `n - s.card`.

## References

* [Stacks Project, Tag 00NP](https://stacks.math.columbia.edu/tag/00NP)
* [Stacks Project, Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ)
-/

open IsLocalRing

namespace MMP.Mori

/-- If `z : Fin n → R` is a regular system of parameters of a Noetherian local ring `R` and `s`
is a finite set of indices, then `R ⧸ Ideal.span (z '' s)` is a regular local ring of Krull
dimension `n - s.card`, and it is a domain. -/
@[mmp "lem_tsr_lib_regular_quotient"]
public theorem IsRegularSystemOfParameters.isRegularLocalRing_quotient_span_image
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}
    (hz : IsRegularSystemOfParameters z) (s : Finset (Fin n)) :
    IsRegularLocalRing (R ⧸ Ideal.span (z '' s)) ∧
      ringKrullDim (R ⧸ Ideal.span (z '' s)) = (n - s.card : ℕ) ∧
      IsDomain (R ⧸ Ideal.span (z '' s)) := by
  have hreg : IsRegularLocalRing R := isRegularLocalRing_of_isRegularSystemOfParameters hz
  set xs : List R := (s.toList ++ sᶜ.toList).map z with hxs
  have hlen : xs.length = n := by
    simp [hxs, Finset.card_add_card_compl]
  have hofList : Ideal.ofList xs = maximalIdeal R := by
    rw [← hz.1, Ideal.ofList]
    congr 1
    ext a
    simp only [hxs, Set.mem_setOf_eq, List.mem_map, List.mem_append, Finset.mem_toList,
      Finset.mem_compl, Set.mem_range]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, em _, hi⟩⟩
  have hspan : (maximalIdeal R).spanFinrank = n := by
    have h := hreg.spanFinrank_maximalIdeal
    rw [hz.2] at h
    exact_mod_cast h
  have htake : Ideal.ofList (xs.take s.card) = Ideal.span (z '' s) := by
    rw [hxs, List.map_append, List.take_left' (by simp), Ideal.ofList]
    congr 1
    ext a
    simp
  obtain ⟨-, h⟩ :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).1 xs hofList (hlen.trans hspan.symm)
  have hc : s.card ≤ xs.length := by
    rw [hlen]
    simpa using Finset.card_le_univ s
  obtain ⟨hq, hdim⟩ := h s.card hc
  rw [htake] at hq hdim
  refine ⟨hq, ?_, IsRegularLocalRing.isDomain _⟩
  have hm := hq.spanFinrank_maximalIdeal
  rw [← hm] at hdim ⊢
  rw [hz.2] at hdim
  have : (maximalIdeal (R ⧸ Ideal.span (z '' s))).spanFinrank + s.card = n := by
    exact_mod_cast hdim
  congr 1
  omega

end MMP.Mori
