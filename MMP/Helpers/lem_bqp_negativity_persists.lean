module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
Helpers of card `lem_bqp_negativity_persists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_negativity_persists` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_negativity_persists

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





section Aux

lemma isCartierCombination_smul_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

lemma isCartierCombination_zero' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩





/-- A positive lower bound on finitely many positive reals. -/
theorem exists_pos_le_of_forall_pos {ι : Type*} (F : Finset ι) (δ : ι → ℝ)
    (h : ∀ i, 0 < δ i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ F, ε ≤ δ i := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨F.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun i _ => h i,
      fun i hi => Finset.inf'_le δ hi⟩

/-- The components of `Θ'` are components of `Θ` when `Supp Θ' ⊆ Supp Θ`. -/
theorem coeff_ne_zero_of_supp_le {X : Scheme.{u}} {Θ Θ' : RDivisor X}
    (h : Θ'.supp ≤ Θ.supp) {P : MMP.Mori.PrimeDivisor X} (hP : Θ'.coeff P ≠ 0) :
    Θ.coeff P ≠ 0 := by
  have h1 : P.genericPoint ∈ Θ'.supp :=
    DivisorWithCoeffs.support_subset_supp hP (primeDivisor_genericPoint_mem_support P)
  obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp (h h1)
  rw [eq_of_genericPoint_mem_primeDivisor_support hPE]
  exact hE

open scoped Classical in
theorem sum_single_apply {X : Scheme.{u}} (s : Finset (MMP.Mori.PrimeDivisor X))
    (t : MMP.Mori.PrimeDivisor X → ℝ) (Q : MMP.Mori.PrimeDivisor X) :
    (∑ P ∈ s, t P • Finsupp.single P (1 : ℝ) : RDivisor X) Q = if Q ∈ s then t Q else 0 := by
  classical
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

end Aux

end Helpers_lem_bqp_negativity_persists
