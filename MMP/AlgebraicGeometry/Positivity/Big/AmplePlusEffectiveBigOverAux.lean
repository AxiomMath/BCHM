module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType

/-!
An arithmetic lemma on dimensions in `WithBot ℕ∞`, used to show that ample plus effective is
big over the base (`AmplePlusEffectiveBigOver.lean`).
-/

@[expose] public section

namespace MMP.AmplePlusEffectiveBigOver

universe u

open CategoryTheory AlgebraicGeometry
open scoped ENNReal
open TopologicalSpace





section Helpers


open scoped Classical in







/-- If `a = d + b` in `WithBot ℕ∞` with `a, b` natural numbers, then `d = a - b`. -/
theorem eq_natCast_sub_of_add_eq {a b : ℕ} {d : WithBot ℕ∞}
    (h : (a : WithBot ℕ∞) = d + b) : d = ((a - b : ℕ) : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((a : ℕ∞) : WithBot ℕ∞) = ((⊤ + (b : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_natCast] at h
        push_cast at h ⊢
        exact h
      rw [top_add] at h2
      exact ENat.coe_ne_top a (WithBot.coe_injective h2)
    | coe n =>
      have h2 : ((a : ℕ∞) : WithBot ℕ∞) = (((n + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        push_cast at h ⊢
        exact_mod_cast h
      have h3 : a = n + b := by exact_mod_cast WithBot.coe_injective h2
      subst h3
      simp

end Helpers

end MMP.AmplePlusEffectiveBigOver
