module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_bcv_rational_affine_subspace_euclidean
public import MMP.Formalized.lem_bcv_poly_rational_coordinates

/-!
# Extension of a rational-valued affine function from a rational affine subspace

For a finite index type `ι`, write `ℝ^ι` for the real vector space `ι → ℝ`, and call a point `x` of
`ℝ^ι` rational when every coordinate `x i` is rational. A rational affine subspace `W ⊆ ℝ^ι` is a
set satisfying `BCHM.IsRationalAffineSubspace`. Every real function `ℓ` on `W` which preserves all
finite affine combinations of points of `W` and takes rational values at the rational points of `W`
agrees on `W` with a rational affine function `x ↦ c ⬝ᵥ x + c₀` on `ℝ^ι`, where `c : ι → ℚ` and
`c₀ : ℚ`.

## Main results

* `BCHM.IsRationalAffineSubspace.exists_rat_eq_dotProduct_add`: if `W : Set (ι → ℝ)` is a rational
  affine subspace and `ℓ : (ι → ℝ) → ℝ` preserves affine combinations of points of `W` and is
  rational at the rational points of `W`, then `ℓ` agrees on `W` with `x ↦ c ⬝ᵥ x + c₀` for some
  `c : ι → ℚ` and `c₀ : ℚ`.

## Implementation notes

The function `ℓ` is a function `(ι → ℝ) → ℝ` whose values outside `W` play no role; every function
`W → ℝ` extends to a function `(ι → ℝ) → ℝ`. Preservation of affine combinations is stated for
families `x : Fin m → ι → ℝ` of points of `W` and weights `a : Fin m → ℝ` with `∑ j, a j = 1`, for
every `m : ℕ`. The coefficients `c` and `c₀` are cast coordinatewise to `ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

namespace MMP.BCHM

/-- Let `W : Set (ι → ℝ)` be a rational affine subspace and `ℓ : (ι → ℝ) → ℝ` a function whose
restriction to `W` preserves finite affine combinations, `ℓ (∑ⱼ aⱼ xⱼ) = ∑ⱼ aⱼ ℓ (xⱼ)` for `xⱼ ∈ W`
and `∑ⱼ aⱼ = 1`, and takes rational values at the points of `W` with rational coordinates. Then
there is a rational affine function `x ↦ c ⬝ᵥ x + c₀` on `ι → ℝ`, with `c : ι → ℚ` and `c₀ : ℚ`,
which agrees with `ℓ` on `W`. -/
@[mmp "lem_bcv_poly_rational_extension"]
public theorem IsRationalAffineSubspace.exists_rat_eq_dotProduct_add {ι : Type*} [Fintype ι]
    {W : Set (ι → ℝ)} (hW : IsRationalAffineSubspace W) (ℓ : (ι → ℝ) → ℝ)
    (hℓ : ∀ (m : ℕ) (x : Fin m → ι → ℝ) (a : Fin m → ℝ), (∀ j, x j ∈ W) → ∑ j, a j = 1 →
      ℓ (∑ j, a j • x j) = ∑ j, a j * ℓ (x j))
    (hℓℚ : ∀ q : ι → ℚ, (fun j => (q j : ℝ)) ∈ W → ∃ r : ℚ, ℓ (fun j => (q j : ℝ)) = r) :
    ∃ (c : ι → ℚ) (c₀ : ℚ), ∀ x ∈ W, ℓ x = (fun j => (c j : ℝ)) ⬝ᵥ x + c₀ := by
  classical
  obtain ⟨m, hm, w₀, e, a, c, hw₀, hli, hdec, hWeq⟩ := hW.exists_rational_coordinates
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card ι) → (ι → ℝ) → ℝ,
      ∀ k x, s k x = ∑ j, (a k j : ℝ) * x j + c k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = fun j => (w₀ j : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin (Fintype.card ι) → ι → ℝ, E = fun k j => (e k j : ℝ) :=
    ⟨_, rfl⟩
  subst hw hE
  have hdec' : ∀ x : ι → ℝ, x = (fun j => (w₀ j : ℝ)) +
      ∑ k, s k x • fun j => (e k j : ℝ) := by
    intro x; simp only [hs]; exact hdec x
  have hWs : ∀ x, x ∈ W ↔ ∀ k : Fin (Fintype.card ι), m ≤ (k : ℕ) → s k x = 0 := by
    intro x; rw [hWeq]; simp only [hs, Set.mem_setOf_eq]
  have hli' := Fintype.linearIndependent_iff.1 hli
  have hcoord : ∀ j k : Fin (Fintype.card ι),
      s k ((fun i => (w₀ i : ℝ)) + fun i => (e j i : ℝ)) = if k = j then 1 else 0 := by
    intro j k
    have h1 := hdec' ((fun i => (w₀ i : ℝ)) + fun i => (e j i : ℝ))
    have h2 : ∑ k, (s k ((fun i => (w₀ i : ℝ)) + fun i => (e j i : ℝ)) -
        if k = j then 1 else 0) • (fun i => (e k i : ℝ)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [sub_eq_zero]
      have := h1
      generalize (∑ k, s k ((fun i => (w₀ i : ℝ)) + fun i => (e j i : ℝ)) •
        fun i => (e k i : ℝ)) = T at this ⊢
      have h3 : (fun i => (w₀ i : ℝ)) + (fun i => (e j i : ℝ)) =
          (fun i => (w₀ i : ℝ)) + T := this
      exact (add_left_cancel h3).symm
    have := hli' _ h2 k
    exact sub_eq_zero.1 this
  have hmem : ∀ k : Fin (Fintype.card ι), (k : ℕ) < m →
      ((fun i => (w₀ i : ℝ)) + fun i => (e k i : ℝ)) ∈ W := by
    intro k hk
    rw [hWs]
    intro l hl
    rw [hcoord]
    have : l ≠ k := fun h => by subst h; omega
    simp [this]
  obtain ⟨r₀, hr₀⟩ := hℓℚ w₀ hw₀
  have hD : ∀ k : Fin (Fintype.card ι), ∃ d : ℚ, (k : ℕ) < m →
      ℓ ((fun i => (w₀ i : ℝ)) + fun i => (e k i : ℝ)) = r₀ + d := by
    intro k
    by_cases hk : (k : ℕ) < m
    · obtain ⟨r, hr⟩ := hℓℚ (w₀ + e k) (by
        have := hmem k hk
        convert this using 1
        funext j; simp)
      refine ⟨r - r₀, fun _ => ?_⟩
      have : ((fun i => (w₀ i : ℝ)) + fun i => (e k i : ℝ)) =
          fun j => ((w₀ + e k) j : ℝ) := by
        funext j; simp
      rw [this, hr]; push_cast; ring
    · exact ⟨0, fun h => absurd h hk⟩
  choose D hD using hD
  refine ⟨∑ k, D k • a k, r₀ + ∑ k, D k * c k, fun x hx => ?_⟩
  have hsx := (hWs x).1 hx
  set y : Fin (Fintype.card ι) → ι → ℝ := fun k =>
    (fun i => (w₀ i : ℝ)) + (if (k : ℕ) < m then fun i => (e k i : ℝ) else 0) with hy
  have hymem : ∀ k, y k ∈ W := by
    intro k
    by_cases hk : (k : ℕ) < m
    · simpa [hy, hk] using hmem k hk
    · simpa [hy, hk] using hw₀
  have hcomb := hℓ (Fintype.card ι + 1) (Fin.cons (fun i => (w₀ i : ℝ)) y)
    (Fin.cons (1 - ∑ k, s k x) (fun k => s k x))
    (by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hw₀
      · simpa using hymem k)
    (by simp [Fin.sum_univ_succ])
  have hsum : (∑ j, (Fin.cons (1 - ∑ k, s k x) (fun k => s k x) :
      Fin (Fintype.card ι + 1) → ℝ) j • (Fin.cons (fun i => (w₀ i : ℝ)) y :
      Fin (Fintype.card ι + 1) → ι → ℝ) j) = x := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hy, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul]
    have : ∑ k, s k x • (if (k : ℕ) < m then fun i => (e k i : ℝ) else 0) =
        ∑ k, s k x • fun i => (e k i : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (k : ℕ) < m
      · simp [hk]
      · rw [hsx k (not_lt.1 hk)]; simp
    rw [this]
    conv_rhs => rw [hdec' x]
    rw [sub_smul, one_smul]
    abel
  rw [hsum] at hcomb
  rw [hcomb, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hr₀]
  have hk : ∀ k, s k x * ℓ (y k) = s k x * (r₀ + D k) := by
    intro k
    by_cases hk : (k : ℕ) < m
    · rw [← hD k hk]; simp [hy, hk]
    · rw [hsx k (not_lt.1 hk)]; simp
  simp only [hk, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot : (fun j => ((∑ k, D k • a k) j : ℝ)) ⬝ᵥ x =
      ∑ k, (D k : ℝ) * (s k x - c k) := by
    have hc : ∀ j, (((∑ k, D k • a k) j : ℚ) : ℝ) = ∑ k, (D k : ℝ) * (a k j : ℝ) := by
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    simp only [dotProduct, hc, hs, add_sub_cancel_right, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdot]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k, s k x * (r₀ : ℝ) = (∑ k, s k x) * r₀ := (Finset.sum_mul ..).symm
  have h2 : ∑ k, s k x * (D k : ℝ) = ∑ k, (D k : ℝ) * s k x :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, h2]
  ring

end MMP.BCHM
