module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Fourfold.StableBase
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
Helpers of card `lem_bqp_mmp_f_persistence`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_mmp_f_persistence` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_mmp_f_persistence

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips MMP.Fourfold




section Aux


lemma isCartierCombination_smul_add_pers {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

lemma isCartierCombination_zero_pers {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩



end Aux

section Exceptional

variable {X Y W : Scheme.{0}}




end Exceptional

end Helpers_lem_bqp_mmp_f_persistence
