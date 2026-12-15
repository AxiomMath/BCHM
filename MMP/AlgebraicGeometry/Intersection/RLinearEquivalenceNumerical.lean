module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# `ℝ`-linearly equivalent divisors are numerically equivalent

Let `k` be a field, `X` a normal variety and `sX : X ⟶ Spec k` a morphism. If `ℝ`-divisors `D` and
`D'` on `X` satisfy `D ∼_ℝ D'`, then `D` and `D'` are numerically equivalent.

The proof writes `D - D' = ∑ rᵢ div(φᵢ)` for real numbers `rᵢ` and rational functions `φᵢ` on `X`.
Every principal divisor `div(φᵢ)` is Cartier, and the pull-back of `div(φᵢ)` to the normalization
of a proper curve `C ⊆ X` is principal, hence of degree `0`. Consequently `D - D'` is `ℝ`-Cartier
and `(D - D') · C = 0` for every proper curve `C ⊆ X`.

## Main results

* `RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver`: if `D ∼_ℝ D'`, then `D` and
  `D'` are numerically equivalent over every morphism `π : X ⟶ U`.

## Implementation notes

The scheme `X` is assumed integral, locally Noetherian, quasi-compact and normal over an
arbitrary field `k`; no smoothness or projectivity is needed. Numerical equivalence is taken over
an arbitrary base `π : X ⟶ U`; absolute numerical equivalence is the case `π = sX`, where every
proper curve is contracted.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open MMP.Mori MMP.Flips

/-- The empty presentation of `0` computes `0 · C = 0`. -/
private theorem isRIntersectionNumber_zero' {k : Type u} [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] (C : ProperCurve sX) :
    IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- A real combination of principal divisors meets every proper curve in `0`, for a suitable
presentation. -/
private theorem isRIntersectionNumber_principal_sum {k : Type u} [Field k]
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

/-- **`ℝ`-linear equivalence implies numerical equivalence.** On a normal variety `X` over a
field `k`, if `D ∼_ℝ D'` then `D` and `D'` are numerically equivalent over every base
`π : X ⟶ U`; in particular (for `π = sX`) they are numerically equivalent. -/
@[mmp "lem_nak_principal_numerically_trivial"]
public theorem RLinearlyEquivalent.isWeilNumericallyEquivalentOver {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) {U : Scheme.{u}} (π : X ⟶ U)
    {D D' : RDivisor X} (h : D.RLinearlyEquivalent D') :
    MMP.Flips.IsWeilNumericallyEquivalentOver k sX π D D' := by
  obtain ⟨n, r, φ, h⟩ := h
  have hcart : ∀ i, (principalDivisor (φ i)).IsCartier := fun i =>
    Divisor.isCartier_principalDivisor (φ i)
  have hc : MMP.Flips.IsCartierCombination (D - D') :=
    ⟨n, r, fun i => principalDivisor (φ i), hcart, by
      rw [h]; simp [toRDivisor_eq_mapCoeffs]⟩
  refine ⟨hc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C _ m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  have hx₂ : x₂ = 0 :=
    (MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ 0 h2
      (isRIntersectionNumber_zero' C)
  obtain ⟨m, r', L', h3⟩ := isRIntersectionNumber_principal_sum (k := k) C n r φ
  rw [h] at h1
  rw [hx₂, (MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ r' L' x₁ 0 h1 h3]

end MMP.Mori.RDivisor
