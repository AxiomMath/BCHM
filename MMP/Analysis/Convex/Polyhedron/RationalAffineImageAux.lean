module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bfm_fourier_motzkin`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_fourier_motzkin` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_fourier_motzkin

open Matrix




def negForm {n : ℕ} (f : (Fin n → ℚ) × ℚ) : (Fin n → ℚ) × ℚ := (-f.1, -f.2)






/-- Lift a form on the last `r` coordinates to the last `r` coordinates of `Fin (s + r)`. -/
def liftForm (s r : ℕ) (f : (Fin r → ℚ) × ℚ) : (Fin (s + r) → ℚ) × ℚ :=
  (Fin.append (0 : Fin s → ℚ) f.1, f.2)



/-- The form `y_i - (M x)_i - c_i` on `Fin (s + r)`. -/
def eqForm {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℚ) (c : Fin s → ℚ) (i : Fin s) :
    (Fin (s + r) → ℚ) × ℚ :=
  (Fin.append (fun k => if k = i then 1 else 0) (fun j => - M i j), - c i)



theorem exists_between_finite {L U : Set ℝ} (hL : L.Finite) (hU : U.Finite)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) : ∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨sInf U, by simp, fun u hu => csInf_le hU.bddBelow hu⟩
  · exact ⟨sSup L, fun l hl => le_csSup hL.bddAbove hl,
      fun u hu => csSup_le hne fun l hl => h l hl u hu⟩

/-- Forget the last coordinate of a form on `Fin (n + 1)`. -/
def dropForm {n : ℕ} (f : (Fin (n + 1) → ℚ) × ℚ) : (Fin n → ℚ) × ℚ :=
  (fun j => f.1 (Fin.castSucc j), f.2)

def combForm {n : ℕ} (α β : ℚ) (f g : (Fin n → ℚ) × ℚ) : (Fin n → ℚ) × ℚ :=
  (α • f.1 + β • g.1, α * f.2 + β * g.2)





end Helpers_lem_bfm_fourier_motzkin
