module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_minkowski_weyl_polyhedra`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_minkowski_weyl_polyhedra` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_minkowski_weyl_polyhedra

open scoped Pointwise



lemma homog_form_sum {n : ℕ} (ℓ : Fin n → ℤ) (d : ℕ) (u : ℤ) (x : Fin n → ℝ) (τ : ℝ) :
    ∑ k : Fin (n+1), ((Fin.snoc (α := fun _ => ℤ) (fun j : Fin n => (d:ℤ) * ℓ j) (-u) :
        Fin (n+1) → ℤ) k : ℝ) * (Fin.snoc (α := fun _ => ℝ) x τ : Fin (n+1) → ℝ) k =
      d * ∑ j, (ℓ j : ℝ) * x j - u * τ := by
  rw [Fin.sum_univ_castSucc]; simp [Finset.mul_sum, mul_assoc]; ring

lemma homog_last_sum {n : ℕ} (x : Fin n → ℝ) (τ : ℝ) :
    ∑ k : Fin (n+1), ((Fin.snoc (α := fun _ => ℤ) (fun _ : Fin n => (0:ℤ)) 1 :
        Fin (n+1) → ℤ) k : ℝ) * (Fin.snoc (α := fun _ => ℝ) x τ : Fin (n+1) → ℝ) k = τ := by
  rw [Fin.sum_univ_castSucc]; simp

lemma form_sum_smul {n : ℕ} {J : Type*} (T : Finset J) (μ : J → ℝ)
    (f : J → Fin n → ℝ) (l : Fin n → ℝ) :
    ∑ k, l k * (∑ j ∈ T, μ j • f j) k = ∑ j ∈ T, μ j * ∑ k, l k * f j k := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring


end Helpers_lem_tzn1_or_minkowski_weyl_polyhedra
