module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
Closure of Cartier combinations under addition and zero, used to show that divisors on
`ℚ`-factorial varieties are `ℝ`-Cartier (`Divisor/QFactorialRCartier.lean`).
-/

@[expose] public section

namespace MMP.QFactorialRCartier

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips

lemma isCartierCombination_add_aux {K : Type*} [DivisionRing K] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {D₁ D₂ : DivisorWithCoeffs K X}
    (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) :
    IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma isCartierCombination_zero_aux {K : Type*} [DivisionRing K] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] : IsCartierCombination (0 : DivisorWithCoeffs K X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩


end MMP.QFactorialRCartier
