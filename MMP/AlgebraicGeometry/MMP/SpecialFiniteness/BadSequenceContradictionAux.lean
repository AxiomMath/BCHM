module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
Helpers of card `lem_bsl_bad_contradiction`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_bad_contradiction` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_bad_contradiction

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux









theorem isCartierCombination_neg' {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D : RDivisor X} (h : IsCartierCombination D) : IsCartierCombination (-D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  exact ⟨m, -r, L, hL, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem isCartierCombination_sub' {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  rw [sub_eq_add_neg]
  exact Helpers_lem_bsl_snc_terminal.isCartierCombination_add h (isCartierCombination_neg' h')

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` has a
discrepancy computed with these choices. -/
theorem exists_isDiscrepancyWith_of_presentation' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver ℂ sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩




end Aux

section Core


end Core

section Data

/-- The possible coefficients of the differents and restricted components. -/
def coeffSet (M J : ℕ) : Set ℝ :=
  {x | ∃ m j : ℕ, m ≤ M ∧ j ≤ J ∧ (x = 1 - 1 / (m : ℝ) ∨ x = (j : ℝ) / m)}

theorem coeffSet_finite (M J : ℕ) : (coeffSet M J).Finite := by
  have hS : ((Set.Iic M) ×ˢ (Set.Iic J) : Set (ℕ × ℕ)).Finite :=
    (Set.finite_Iic M).prod (Set.finite_Iic J)
  refine ((hS.image (fun p : ℕ × ℕ => 1 - 1 / (p.1 : ℝ))).union
    (hS.image (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1))).subset ?_
  rintro x ⟨m, j, hm, hj, h | h⟩
  · exact Or.inl ⟨(m, j), ⟨hm, hj⟩, h.symm⟩
  · exact Or.inr ⟨(m, j), ⟨hm, hj⟩, h.symm⟩

theorem zero_mem_coeffSet (M J : ℕ) : (0 : ℝ) ∈ coeffSet M J :=
  ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Or.inr (by simp)⟩

/-- The set of coefficients attached to the bounds `c` and `β`. -/
noncomputable def coeffSetOf (c β : ℝ) : Set ℝ :=
  coeffSet ⌊1 / (1 - c)⌋₊ ⌊(⌊1 / (1 - c)⌋₊ : ℝ) * c / β⌋₊

theorem coeffSetOf_finite (c β : ℝ) : (coeffSetOf c β).Finite :=
  coeffSet_finite _ _

theorem zero_mem_coeffSetOf (c β : ℝ) : (0 : ℝ) ∈ coeffSetOf c β :=
  zero_mem_coeffSet _ _

/-- A finitely supported function bounded above by `1` is bounded by some `c < 1`. -/
theorem exists_bound_lt_one {ι : Type*} (f : ι →₀ ℝ) (h : ∀ i, f i < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, f i ≤ c := by
  classical
  by_cases hs : f.support.Nonempty
  · obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image f.support f hs
    refine ⟨max 0 (f i₀), le_max_left _ _, max_lt one_pos (h i₀), fun i => ?_⟩
    by_cases hi : i ∈ f.support
    · exact (hmax i hi).trans (le_max_right _ _)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact le_max_left _ _
  · refine ⟨0, le_rfl, one_pos, fun i => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have : f i = 0 := Finsupp.notMem_support_iff.mp (by rw [hs]; simp)
    rw [this]





end Data

section Pair










end Pair

section Step


end Step

section Main



end Main

end Helpers_lem_bsl_bad_contradiction
