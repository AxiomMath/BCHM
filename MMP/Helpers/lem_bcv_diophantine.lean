module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bcv_diophantine`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_diophantine` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_diophantine


/-- A finite family of rationals has a common positive natural denominator. -/
theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * q i = z := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨(c : ℤ) * (q i).num, ?_⟩
  rw [hc]
  push_cast
  rw [mul_comm ((q i).den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- For linearly independent rational vectors `eᵢ`, every rational vector `b` of coefficients is
realised by a rational functional `β`: `β ⬝ eᵢ = bᵢ`. -/
theorem exists_rat_functional {n m : ℕ} {e : Fin m → Fin n → ℚ}
    (hind : LinearIndependent ℚ e) (b : Fin m → ℚ) :
    ∃ β : Fin n → ℚ, ∀ i, ∑ j, β j * e i j = b i := by
  classical
  let Φ : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Fintype.linearCombination ℚ e
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hind.fintypeLinearCombination_injective)
  have hΨe : ∀ i, Ψ (e i) = Pi.single i 1 := by
    intro i
    have h1 : Φ (Pi.single i 1) = e i := by simp [Φ]
    rw [← h1]
    exact LinearMap.congr_fun hΨ (Pi.single i 1)
  have hexp : ∀ i, e i = ∑ j, e i j • (Pi.single j 1 : Fin n → ℚ) := by
    intro i; ext l; simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ i k, ∑ j, e i j * Ψ (Pi.single j 1) k = (Pi.single i 1 : Fin m → ℚ) k := by
    intro i k
    rw [← hΨe i]
    conv_rhs => rw [hexp i]
    simp [map_sum, Finset.sum_apply]
  refine ⟨fun j => ∑ k, b k * Ψ (Pi.single j 1) k, fun i => ?_⟩
  calc ∑ j, (∑ k, b k * Ψ (Pi.single j 1) k) * e i j
      = ∑ k, b k * ∑ j, e i j * Ψ (Pi.single j 1) k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = b i := by
        simp only [key]
        simp [Pi.single_apply]




end Helpers_lem_bcv_diophantine
