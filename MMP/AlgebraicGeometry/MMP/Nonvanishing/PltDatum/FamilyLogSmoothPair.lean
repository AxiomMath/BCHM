module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Log smooth boundaries attached to a plt datum

Let `X` be a smooth variety over a field `k`, `S` a prime divisor on `X`, `B` an `ℝ`-divisor and
`A₀` a `ℚ`-divisor, and let `D` be a plt datum for `(X, S, B, A₀)`, a term of
`BCHM.NonvanishingPltDatum`. `D` includes a real number `α > 0` with `α ≤ min(b_k, 1 - b_k)` for
every coefficient `b_k` of `B`, and `ℚ`-divisors `A = A' / a` and `H = H' / h`, where `A'` and `H'`
are reduced effective divisors, `a, h ≥ 2`, and the components of `S`, `A'`, `H'` and `B` are
pairwise distinct and form an snc divisor. For an `ℝ`-divisor `B'` supported on the components of
`B` with `‖B' - B‖ < α` in the sup norm, and for `t ∈ [0, 1]`, the divisor
`Δ(B', t) = S + A + B' + t H` is a boundary with round-down `S`, and `(X, Δ(B', t))` is a log
smooth log pair. The coefficients of the components of `S`, `A'`, `H'` and `B` in `Δ(B', t)` are
`1`, `1/a`, `t/h` and the coefficients `b'_k` of `B'`, which satisfy `0 < b'_k < 1`.

## Main results

* `BCHM.NonvanishingPltDatum.isLogSmooth_and_isBoundary_and_roundDown_eq`: `(X, Δ(B', t))` is log
  smooth, `Δ(B', t)` is a boundary and `⌊Δ(B', t)⌋ = S`.

## Implementation notes

The condition that `B'` is supported on the components of `B` is `B'.support ⊆ B.support`, the norm
is `Mori.DivisorWithCoeffs.supNorm`, and the prime divisor `S` is the divisor `Finsupp.single S 1`.
A pair `(B', t)` with `B'.support ⊆ B.support`, `0 < t ≤ 1` and `‖B' - B‖ < α t` satisfies
`0 ≤ t ≤ 1` and `‖B' - B‖ < α`, so the conclusions of
`BCHM.NonvanishingPltDatum.isLogSmooth_and_isBoundary_and_roundDown_eq` hold for it.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety_aux {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : Mori.PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : Mori.PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- A reduced divisor whose components are among those of an snc divisor is snc. -/
private theorem isSNCDivisor_of_support_subset_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {D D' : Divisor X} (hD : IsSNCDivisor sX D)
    (hD' : ∀ E, D'.coeff E = 0 ∨ D'.coeff E = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sX D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hjE⟩ := hD.2.2 p hp
  refine ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz, ?_, ?_⟩
  · intro E E' hEE'
    have h1 := congrArg Subtype.val (hj hEE')
    exact Subtype.ext h1
  · intro E
    exact hjE ⟨E.1, h E.2.1, E.2.2⟩

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq {R : Type*} [Zero R] {X : Scheme.{u}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold Intersection.reducedDivisor
  rw [Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

/-- The coefficients of a divisor of sup norm `< r` have absolute value `< r`. -/
private theorem abs_coeff_lt_of_supNorm_lt {X : Scheme.{u}} (E : RDivisor X) {r : ℝ}
    (h : DivisorWithCoeffs.supNorm E < r) (P : Mori.PrimeDivisor X) : |E.coeff P| < r := by
  refine lt_of_le_of_lt ?_ h
  by_cases hP : P ∈ E.support
  · have := Finset.le_sup (f := fun P => ‖E.coeff P‖₊) hP
    unfold DivisorWithCoeffs.supNorm
    have h2 : ((‖E.coeff P‖₊ : NNReal) : ℝ) ≤ ((E.support.sup fun P => ‖E.coeff P‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr this
    simpa using h2
  · rw [Finsupp.notMem_support_iff] at hP
    rw [DivisorWithCoeffs.coeff_apply, hP]
    unfold DivisorWithCoeffs.supNorm
    simp

/-- For a plt datum `D` for `(X, S, B, A₀)`, an `ℝ`-divisor `B'` supported on the components of `B`
with `‖B' - B‖ < D.α` and `t ∈ [0, 1]`, the divisor `Δ = S + D.A + B' + t D.H` makes `(X, Δ)` a
log smooth log pair, `Δ` is a boundary, and `⌊Δ⌋ = S`. -/
@[mmp "lem_bnv_plt_family_pair"]
public theorem NonvanishingPltDatum.isLogSmooth_and_isBoundary_and_roundDown_eq
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X}
    {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} (hB' : B'.support ⊆ B.support)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsLogSmooth sX (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ∧
      IsBoundary (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ∧
      DivisorWithCoeffs.roundDown
          (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) =
        Finsupp.single S 1 := by
  classical
  have hnorm : ∀ P, |B'.coeff P - B.coeff P| < D.α := fun P => by
    have := abs_coeff_lt_of_supNorm_lt (B' - B) hB'B P
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hA : ∀ P, D.A.toRDivisor P = (D.a : ℝ)⁻¹ * (D.A' P : ℝ) := fun P => by
    rw [D.A_eq]
    show (((D.a : ℚ)⁻¹ * (D.A' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  have hH : ∀ P, D.H.toRDivisor P = (D.h : ℝ)⁻¹ * (D.H' P : ℝ) := fun P => by
    rw [D.H_eq]
    show (((D.h : ℚ)⁻¹ * (D.H' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  set Δ : RDivisor X := Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor with hΔ
  have hcoeff : ∀ P, Δ P = (Finsupp.single S (1 : ℝ) : RDivisor X) P +
        (D.a : ℝ)⁻¹ * (D.A' P : ℝ) + B' P + t * ((D.h : ℝ)⁻¹ * (D.H' P : ℝ)) := fun P => by
    rw [← hA, ← hH]
    simp [hΔ]
  have ha : (2 : ℝ) ≤ D.a := by exact_mod_cast D.two_le_a
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.two_le_h
  have hB'S : B' S = 0 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h))) D.coeff_self
  have key : ∀ P, (P = S → Δ P = 1) ∧ (P ≠ S → 0 ≤ Δ P ∧ Δ P < 1) ∧
      (Δ P ≠ 0 → P = S ∨ D.A' P ≠ 0 ∨ D.H' P ≠ 0 ∨ B P ≠ 0) := by
    intro P
    have hB'0 : B P = 0 → B' P = 0 := fun h => by
      by_contra h'
      exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h'))) h
    refine ⟨fun hPS => ?_, fun hPS => ?_, fun hne => ?_⟩
    · subst hPS
      have h1 : D.A' P = 0 := by
        by_contra h
        exact (D.ne_and_coeff_eq_zero_of_coeff_A' P h).1 rfl
      have h2 : D.H' P = 0 := by
        by_contra h
        exact (D.ne_and_coeff_eq_zero_of_coeff_H' P h).1 rfl
      rw [hcoeff, h1, h2, hB'S]
      simp
    · have hs : (Finsupp.single S (1 : ℝ) : RDivisor X) P = 0 := Finsupp.single_eq_of_ne' hPS.symm
      rw [hcoeff, hs]
      by_cases h1 : D.A' P = 0
      · by_cases h2 : D.H' P = 0
        · rw [h1, h2]
          by_cases hb : B P = 0
          · rw [hB'0 hb]; simp
          · obtain ⟨hl, hr⟩ := D.α_le_coeff P hb
            have hl' : D.α ≤ B P := hl
            have hr' : D.α ≤ 1 - B P := hr
            have hn : -D.α < B' P - B P ∧ B' P - B P < D.α := abs_lt.mp (hnorm P)
            simp only [Int.cast_zero, mul_zero, zero_add, add_zero]
            constructor <;> linarith [hn.1, hn.2]
        · obtain ⟨-, hb⟩ := D.ne_and_coeff_eq_zero_of_coeff_H' P h2
          have hb0 : B P = 0 := hb
          have h3 : D.H' P = 1 := (D.coeff_H' P).resolve_left h2
          rw [h1, h3, hB'0 hb0]
          simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_one, mul_one]
          have : 0 < (D.h : ℝ)⁻¹ := by positivity
          have : (D.h : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hh
          constructor <;> nlinarith
      · obtain ⟨-, hb, hH0⟩ := D.ne_and_coeff_eq_zero_of_coeff_A' P h1
        have hb0 : B P = 0 := hb
        have hH00 : D.H' P = 0 := hH0
        have h3 : D.A' P = 1 := (D.coeff_A' P).resolve_left h1
        rw [h3, hH00, hB'0 hb0]
        simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_one, mul_one, add_zero]
        have : 0 < (D.a : ℝ)⁻¹ := by positivity
        have : (D.a : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) ha
        constructor <;> linarith
    · by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨h0, h1, h2, h3⟩ := hcon
      apply hne
      have hs : (Finsupp.single S (1 : ℝ) : RDivisor X) P = 0 := Finsupp.single_eq_of_ne' (Ne.symm h0)
      rw [hcoeff, h1, h2, hB'0 h3, hs]
      simp
  have hnn : ∀ P, 0 ≤ Δ P := fun P => by
    by_cases hPS : P = S
    · rw [(key P).1 hPS]; norm_num
    · exact ((key P).2.1 hPS).1
  have hle : ∀ P, Δ P ≤ 1 := fun P => by
    by_cases hPS : P = S
    · rw [(key P).1 hPS]
    · exact ((key P).2.1 hPS).2.le
  refine ⟨⟨⟨D.isLogSmooth.isLogPair.isNormalVariety, hnn,
    ⟨n + 1, K, D.isCanonicalDivisor, ?_⟩⟩, D.isLogSmooth.isSmoothScheme, ?_⟩,
    fun P => ⟨hnn P, hle P⟩, ?_⟩
  · exact isCartierCombination_of_isSmoothVariety_aux sX _
  · refine isSNCDivisor_of_support_subset_aux D.isSNCDivisor_A' ?_ ?_
    · intro P
      rw [coeff_reducedDivisor_eq]
      by_cases h : Δ P ≠ 0 <;> simp [h]
    · intro P hP
      have hP1 : Δ P ≠ 0 := by
        by_contra h0
        have := coeff_reducedDivisor_eq Δ P
        rw [if_neg (by simpa using h0)] at this
        exact (Finsupp.mem_support_iff.mp hP) this
      have hr : (Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B)) P =
          if (Finsupp.single S (1 : ℝ) + B) P ≠ 0 then 1 else 0 :=
        coeff_reducedDivisor_eq (Finsupp.single S (1 : ℝ) + B) P
      have hA'0 : D.A' P = 0 ∨ D.A' P = 1 := D.coeff_A' P
      have hH'0 : D.H' P = 0 ∨ D.H' P = 1 := D.coeff_H' P
      have hSBne : P = S ∨ B P ≠ 0 → (Finsupp.single S (1 : ℝ) + B) P ≠ 0 := by
        rintro (rfl | h)
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, show B P = 0 from D.coeff_self]
          norm_num
        · by_cases hPS : P = S
          · subst hPS; exact absurd D.coeff_self h
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hPS), zero_add]; exact h
      have hr01 : (Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B)) P = 0 ∨
          (Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B)) P = 1 := by
        rw [hr]; split_ifs <;> simp
      have hr1 : (P = S ∨ B P ≠ 0) → (Intersection.reducedDivisor
          (Finsupp.single S (1 : ℝ) + B)) P = 1 := fun h => by
        rw [hr, if_pos (hSBne h)]
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply]
      rcases (key P).2.2 hP1 with h | h | h | h
      · have := hr1 (Or.inl h); omega
      · omega
      · omega
      · have := hr1 (Or.inr h); omega
  · refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPS : P = S
    · subst hPS
      have := (key P).1 rfl
      show ⌊Δ P⌋ = (Finsupp.single P (1 : ℤ)) P
      rw [this]; simp
    · have h := (key P).2.1 hPS
      show ⌊Δ P⌋ = (Finsupp.single S (1 : ℤ)) P
      rw [Finsupp.single_eq_of_ne' (Ne.symm hPS)]
      exact Int.floor_eq_zero_iff.mpr ⟨h.1, h.2⟩

end MMP.BCHM
