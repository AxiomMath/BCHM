module

public import Mathlib
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
# Orders of pulled-back regular functions along a prime divisor

Let `μ : X' ⟶ X` be a dominant morphism of integral schemes, with `X'` locally Noetherian and
normal, and let `P` be a prime divisor of `X'` with generic point `η_P`. A rational function
`a ∈ 𝒪_{X,μ(η_P)}` regular at the centre `μ(η_P)` of `P` pulls back to a rational function on `X'`
regular at `η_P`, so `ord_P(μ^* a) ≥ 0`; if `a` is a unit of `𝒪_{X,μ(η_P)}`, then
`ord_P(μ^* a) = 0`. These are the facts which make the order along `P` of the pull-back of a
Cartier divisor independent of the local equation chosen at `μ(η_P)`.

The file also records two elementary inequalities used to perturb an `ℝ`-divisor without changing
its round-down: a finite family of positive bounds admits a common positive scale
(`Finset.exists_pos_mul_abs_lt`), and `⌊b'⌋ = ⌊b⌋` whenever `b ≤ b' ≤ (1 + ε) b` with `ε b`
smaller than `1 - Int.fract b` (`Int.floor_eq_of_le_of_le_add_mul`).

## Main results

* `MMP.Mori.functionFieldMap_algebraMap_ne_zero`: a nonzero element of a stalk of `X` pulls back
  to a nonzero rational function on `X'`.
* `MMP.Mori.PrimeDivisor.ord_functionFieldMap_algebraMap_nonneg`: `ord_P(μ^* a) ≥ 0` for `a`
  regular at `μ(η_P)`.
* `MMP.Mori.PrimeDivisor.ord_functionFieldMap_algebraMap_unit`: `ord_P(μ^* w) = 0` for `w` a unit
  at `μ(η_P)`.
* `Finset.exists_pos_mul_abs_lt`, `Int.floor_eq_of_le_of_le_add_mul`: the two inequalities.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/-! ### Elementary inequalities -/

/-- For finitely many positive bounds `g i` there is `ε > 0` with `ε |f i| < g i` for all `i`. -/
theorem Finset.exists_pos_mul_abs_lt {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (f g : ι → K) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ ε : K, 0 < ε ∧ ∀ i ∈ s, ε * |f i| < g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s hj ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hgj := hg j (Finset.mem_insert_self _ _)
    have hq : 0 < g j / (|f j| + 1) := div_pos hgj (by positivity)
    refine ⟨min ε (g j / (|f j| + 1)), lt_min hε hq, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · calc min ε (g i / (|f i| + 1)) * |f i| ≤ g i / (|f i| + 1) * |f i| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < g i := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg (f i)]
    · calc min ε (g j / (|f j| + 1)) * |f i| ≤ ε * |f i| :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        _ < g i := h i hi

/-- A perturbation `b ≤ b' ≤ b + ε b` of `b ≥ 0` keeps the round-down `⌊b⌋` as long as `ε b` stays
below the distance `1 - Int.fract b` from `b` to the next integer. -/
theorem Int.floor_eq_of_le_of_le_add_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] {b b' ε : K} (h1 : b ≤ b') (h2 : b' ≤ b + ε * b)
    (hb : 0 ≤ b) (hε : b ≠ 0 → ε * b < 1 - Int.fract b) : ⌊b'⌋ = ⌊b⌋ := by
  rcases eq_or_ne b 0 with rfl | h0
  · rw [show b' = 0 by linarith]
  · rw [Int.floor_eq_iff]
    refine ⟨(Int.floor_le b).trans h1, ?_⟩
    have := hε h0
    rw [Int.fract] at this
    linarith

/-! ### Orders of pull-backs -/

namespace MMP.Mori

variable {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] (μ : X' ⟶ X) [IsDominant μ]

/-- The pull-back `μ^* a ∈ k(X')` of a nonzero element `a` of a stalk of `X` is nonzero. -/
theorem functionFieldMap_algebraMap_ne_zero {x : X} {a : X.presheaf.stalk x} (ha : a ≠ 0) :
    functionFieldMap μ (algebraMap _ X.functionField a) ≠ 0 :=
  (map_ne_zero _).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ha))

namespace PrimeDivisor

variable [IsLocallyNoetherian X'] [IsNormal X'] (P : PrimeDivisor X')

/-- `ord_P(μ^* a) ≥ 0` for `a` regular at the centre `μ(η_P)` of `P`. -/
theorem ord_functionFieldMap_algebraMap_nonneg {a : X.presheaf.stalk (μ P.genericPoint)}
    (ha : a ≠ 0) :
    0 ≤ X'.ord (functionFieldMap μ (algebraMap _ X.functionField a)) P.genericPoint := by
  have h1 : P.divisorialValuation (functionFieldMap μ (algebraMap _ X.functionField a)) ≤ 1 := by
    rw [divisorialValuation_le_one_iff, functionFieldMap_algebraMap_stalk]
    exact ⟨_, rfl⟩
  rw [P.divisorialValuation_eq_exp_neg_ord (functionFieldMap_algebraMap_ne_zero μ ha),
    ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

/-- `ord_P(μ^* w) = 0` for `w` a unit at the centre `μ(η_P)` of `P`. -/
theorem ord_functionFieldMap_algebraMap_unit (w : (X.presheaf.stalk (μ P.genericPoint))ˣ) :
    X'.ord (functionFieldMap μ (algebraMap _ X.functionField
      (w : X.presheaf.stalk (μ P.genericPoint)))) P.genericPoint = 0 := by
  have h1 := ord_functionFieldMap_algebraMap_nonneg μ P w.ne_zero
  have h2 := ord_functionFieldMap_algebraMap_nonneg μ P (w⁻¹).ne_zero
  have h3 := Scheme.ord_mul (x := P.genericPoint)
    (functionFieldMap_algebraMap_ne_zero μ w.ne_zero)
    (functionFieldMap_algebraMap_ne_zero μ (w⁻¹).ne_zero)
  rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
    map_one] at h3
  have h4 := Scheme.ord_mul (X := X') (x := P.genericPoint) (one_ne_zero (α := X'.functionField))
    one_ne_zero
  rw [mul_one] at h4
  omega

end PrimeDivisor

end MMP.Mori
