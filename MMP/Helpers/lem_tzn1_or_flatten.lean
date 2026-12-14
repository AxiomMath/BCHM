module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_flatten`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_flatten` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_flatten

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Finset






theorem not_mem_bot_closeds' {B : Scheme.{u}} {x : B}
    (hx : x ∈ (⊥ : TopologicalSpace.Closeds B)) : False := by
  have : x ∈ ((⊥ : TopologicalSpace.Closeds B) : Set B) := hx
  rw [TopologicalSpace.Closeds.coe_bot] at this
  exact this

theorem mem_support_pow' {B : Scheme.{u}} (J : B.IdealSheafData) (n : ℕ) {x : B}
    (hx : x ∈ (J ^ n).support) : x ∈ J.support := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds' hx).elim
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

theorem exists_mem_support_of_mem_support_prod' {B : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (J : ι → B.IdealSheafData) {x : B} (hx : x ∈ (∏ i ∈ s, J i).support) :
    ∃ i ∈ s, x ∈ (J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds' hx).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩


/-- A nonnegative vector `y` vanishing where `y₀` does can be moved a small step past `y₀`. -/
theorem exists_delta {n : Type*} [Fintype n] (y₀ y : n → ℝ) (hy₀ : ∀ j, 0 ≤ y₀ j)
    (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, y₀ j = 0 → y j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 0 ≤ y₀ j - δ * (y j - y₀ j) := by
  classical
  set T : ℝ := ∑ j, y j / y₀ j with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (hy j) (hy₀ j)
  refine ⟨1 / (1 + T), by positivity, fun j => ?_⟩
  by_cases h0 : y₀ j = 0
  · rw [h0, hz j h0]; simp
  · have hpos : 0 < y₀ j := lt_of_le_of_ne (hy₀ j) (Ne.symm h0)
    have h1 : y j / y₀ j ≤ T :=
      Finset.single_le_sum (f := fun j => y j / y₀ j) (fun j _ => div_nonneg (hy j) (hy₀ j))
        (Finset.mem_univ j)
    have h2 : y j ≤ T * y₀ j := by
      rw [div_le_iff₀ hpos] at h1; exact h1
    have h3 : 1 / (1 + T) * y j ≤ y₀ j := by
      have : 1 / (1 + T) * y j ≤ 1 / (1 + T) * (T * y₀ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      refine this.trans ?_
      have : 1 / (1 + T) * (T * y₀ j) = T / (1 + T) * y₀ j := by ring
      rw [this]
      have : T / (1 + T) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h4 : 0 ≤ 1 / (1 + T) * y₀ j := by positivity
    nlinarith

end Helpers_lem_tzn1_or_flatten
