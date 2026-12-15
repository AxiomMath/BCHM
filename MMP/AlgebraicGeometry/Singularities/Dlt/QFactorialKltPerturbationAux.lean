module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity

/-!
Helpers of card `lem_bcv_dlt_klt_perturbation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_dlt_klt_perturbation` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_dlt_klt_perturbation

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open scoped WithZero
variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

section Coefficients

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

lemma coeff_sub_smul_roundDown' (Δ : RDivisor X) (ε : ℝ) (P : MMP.Mori.PrimeDivisor X) :
    (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P =
      Δ.coeff P - ε * (⌊Δ.coeff P⌋ : ℝ) := by
  rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
    DivisorWithCoeffs.coeff_roundDown, smul_eq_mul]

lemma coeff_sub_smul_roundDown_nonneg' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) (hb1 : Δ.coeff P ≤ 1) {ε : ℝ} (hε₁ : ε ≤ 1) :
    0 ≤ (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P := by
  rw [coeff_sub_smul_roundDown']
  rcases hb1.lt_or_eq with h | h
  · simpa [Int.floor_eq_zero_iff.mpr ⟨hb0, h⟩] using hb0
  · rw [h, Int.floor_one, Int.cast_one, mul_one]
    linarith

lemma coeff_sub_smul_roundDown_lt_one' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) (hb1 : Δ.coeff P ≤ 1) {ε : ℝ} (hε₀ : 0 < ε) :
    (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P < 1 := by
  rw [coeff_sub_smul_roundDown']
  rcases hb1.lt_or_eq with h | h
  · simpa [Int.floor_eq_zero_iff.mpr ⟨hb0, h⟩] using h
  · rw [h, Int.floor_one, Int.cast_one, mul_one]
    linarith

lemma coeff_sub_smul_roundDown_ne_zero' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) {ε : ℝ}
    (h : (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P ≠ 0) :
    Δ.coeff P ≠ 0 := by
  intro h0
  apply h
  rw [coeff_sub_smul_roundDown', h0]
  simp

end Coefficients

/-! ### `ℝ`-Cartier divisors on a `ℚ`-factorial variety -/

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

lemma isCartierCombination_smul_add' {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

lemma isCartierCombination_zero'' : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩



end Cartier


lemma exists_isMultiplicityAlong'' {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) (hX : IsNormalVariety k sX)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F)
    {E : ProperDivisorOver k sX} (hE : E.valuation = F) :
    ∃ μ : ℝ, IsMultiplicityAlong sX G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hF, hE, hLc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

end Helpers_lem_bcv_dlt_klt_perturbation
