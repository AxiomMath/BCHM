module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
Helpers of card `lem_nak_principal_numerically_trivial`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_nak_principal_numerically_trivial` is a card.
-/

@[expose] public section

namespace Helpers_lem_nak_principal_numerically_trivial

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- The empty presentation of `0` computes `0 · C = 0`. -/
theorem isRIntersectionNumber_zero' {k : Type u} [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] (C : ProperCurve sX) :
    IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- A real combination of principal divisors meets every proper curve in `0`, for a suitable
presentation. -/
theorem isRIntersectionNumber_principal_sum {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] (C : ProperCurve sX) :
    ∀ (n : ℕ) (r : Fin n → ℝ) (φ : Fin n → (RationalFunctions X)ˣ),
      ∃ (m : ℕ) (r' : Fin m → ℝ) (L : Fin m → Divisor X),
        IsRIntersectionNumber k sX (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)))
          r' L C 0 := by
  intro n
  induction n with
  | zero =>
    intro r φ
    exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Fin.elim0, by simp,
      fun j => j.elim0, by simp⟩
  | succ n ih =>
    intro r φ
    obtain ⟨m, r', L, h1⟩ := ih (fun i => r i.castSucc) (fun i => φ i.castSucc)
    have hL := Divisor.linearlyEquivalent_principalDivisor_zero (φ (Fin.last n))
    obtain ⟨m₂, r₂, L₂, x₂, h2⟩ := exists_isRIntersectionNumber (k := k) (sX := sX)
      (isCartierCombination_toRDivisor_of_linearlyEquivalent_zero hL) C
    have hx₂ := eq_zero_of_isRIntersectionNumber_of_linearlyEquivalent hL C h2
    subst hx₂
    have h3 := (IsRIntersectionNumber.eq_and_linear k sX C).2 _ _ r' L r₂ L₂ 0 0 1 (r (Fin.last n))
      h1 h2
    have e : ∑ i : Fin (n + 1), r i • Divisor.toRDivisor (principalDivisor (φ i)) =
        (1 : ℝ) • (∑ i : Fin n, r i.castSucc • Divisor.toRDivisor (principalDivisor (φ i.castSucc)))
          + r (Fin.last n) • Divisor.toRDivisor (principalDivisor (φ (Fin.last n))) := by
      rw [Fin.sum_univ_castSucc, one_smul]
    rw [e]
    have h0 : (1 : ℝ) * 0 + r (Fin.last n) * 0 = 0 := by ring
    rw [h0] at h3
    exact ⟨_, _, _, h3⟩

end Helpers_lem_nak_principal_numerically_trivial
