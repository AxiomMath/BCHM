module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SNC

/-!
Helpers of card `lem_tsr_blow_coordinate_parameters`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_blow_coordinate_parameters` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_blow_coordinate_parameters

open MvPolynomial IsLocalRing
open Classical
open Classical

section Auxiliary


variable {k : Type*} [Field k] {ι : Type*} (J : Set ι)

/-- The retraction of `k[x_i : i ∈ ι]` onto the polynomial ring in the variables outside `J`,
killing the variables in `J`. -/
noncomputable def killVars : MvPolynomial ι k →ₐ[k] MvPolynomial ↥Jᶜ k :=
  aeval fun i => if h : i ∈ J then 0 else X ⟨i, h⟩

/-- The inclusion of the polynomial ring in the variables outside `J`. -/
noncomputable def includeVars : MvPolynomial ↥Jᶜ k →ₐ[k] MvPolynomial ι k :=
  rename Subtype.val

lemma killVars_includeVars (p : MvPolynomial ↥Jᶜ k) :
    killVars J (includeVars J p) = p := by
  have : (killVars J).comp (includeVars J) = AlgHom.id k (MvPolynomial ↥Jᶜ k) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have h : (i : ι) ∉ J := i.2
    simp [killVars, includeVars, h]
  exact AlgHom.congr_fun this p

lemma killVars_X_of_mem {j : ι} (hj : j ∈ J) :
    killVars J (X j : MvPolynomial ι k) = 0 := by
  simp [killVars, hj]

lemma sub_includeVars_killVars_mem (p : MvPolynomial ι k) :
    p - includeVars J (killVars J p) ∈
      Ideal.span ((fun j => (X j : MvPolynomial ι k)) '' J) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVars, includeVars]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
  | mul_X p i hp =>
    by_cases hi : i ∈ J
    · have : p * X i - includeVars J (killVars J (p * X i)) = p * X i := by
        simp [killVars_X_of_mem J hi]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · have : p * X i - includeVars J (killVars J (p * X i)) =
          (p - includeVars J (killVars J p)) * X i := by
        simp [killVars, includeVars, hi, sub_mul]
      rw [this]
      exact Ideal.mul_mem_right _ _ hp

end Auxiliary

lemma cancel_nat (a b : WithBot ℕ∞) (c : ℕ) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : a + c = b + c) : a = b := by
  lift a to ℕ∞ using ha
  lift b to ℕ∞ using hb
  have h' : ((a + c : ℕ∞) : WithBot ℕ∞) = ((b + c : ℕ∞) : WithBot ℕ∞) := by
    rw [WithBot.coe_add, WithBot.coe_add]
    exact h
  have := WithBot.coe_injective h'
  congr 1
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe b => exfalso; simp at this; exact absurd this.symm (by simp)
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exfalso; simp at this
    | coe b =>
      have : a + c = b + c := by exact_mod_cast this
      congr 1; omega

lemma ringKrullDim_mvPolynomial_eq_natCard (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp [ENat.card_eq_coe_natCard]

lemma exists_nat_of_le_natCast {c : WithBot ℕ∞} {N : ℕ} (hbot : c ≠ ⊥) (hle : c ≤ N) :
    ∃ c1 : ℕ, c = c1 := by
  lift c to ℕ∞ using hbot
  have hle' : c ≤ (N : ℕ∞) := by exact_mod_cast hle
  have : c ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top N) hle'
  lift c to ℕ using this
  exact ⟨c, rfl⟩

section Dimension


variable {k : Type*} [Field k] {ι : Type*} [Finite ι] (J : Set ι)


end Dimension


end Helpers_lem_tsr_blow_coordinate_parameters
