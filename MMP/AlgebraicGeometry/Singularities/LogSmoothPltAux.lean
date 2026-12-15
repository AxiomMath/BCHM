module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
An arithmetic lemma on codimensions in `WithBot ℕ∞`, used to show that log smooth pairs whose
reduced part is at most one prime divisor are plt (`LogSmoothPlt.lean`).
-/

@[expose] public section

namespace MMP.LogSmoothPlt

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- If `d + c = n` and `d + 2 ≤ n` in `WithBot ℕ∞`, then `2 ≤ c`. -/
theorem two_le_of_add_eq_aux {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n)
    (h2 : d + 2 ≤ n) : 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + c = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, top_add]
      rw [this] at h
      exact ENat.top_ne_natCast n (WithBot.coe_injective h)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top => exact le_top
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        have h2' : d + 2 ≤ n := by
          rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = (((d + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
            show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe,
            Nat.cast_le] at h2
          exact h2
        exact_mod_cast (show 2 ≤ c by omega)


end MMP.LogSmoothPlt
