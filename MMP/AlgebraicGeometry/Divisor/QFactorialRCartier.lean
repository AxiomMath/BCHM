module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Divisors on $\mathbb{Q}$-factorial varieties are $\mathbb{R}$-Cartier

On a $\mathbb{Q}$-factorial normal variety $X$ every Weil divisor has a positive integral multiple
that is Cartier. Writing an $\mathbb{R}$-divisor $D = \sum_P d_P P$ as $\sum_P (d_P / m_P)(m_P P)$
with each $m_P P$ Cartier exhibits $D$ as an $\mathbb{R}$-linear combination of Cartier divisors,
that is, $D$ is $\mathbb{R}$-Cartier.

## Main results

* `Fourfold.IsQFactorial.isCartierCombination`: on a $\mathbb{Q}$-factorial normal variety every
  divisor with coefficients in a division ring of characteristic zero is a combination of Cartier
  divisors.

## Implementation notes

The coefficients are taken in any division ring $K$ of characteristic zero rather than only in
$\mathbb{R}$, since only division by positive integers is needed. For $K = \mathbb{R}$ this says
that every $\mathbb{R}$-divisor is $\mathbb{R}$-Cartier, and for $K = \mathbb{Q}$ that every
$\mathbb{Q}$-divisor is $\mathbb{Q}$-Cartier.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Fourfold

open MMP.Mori MMP.Flips

private lemma isCartierCombination_add_aux {K : Type*} [DivisionRing K] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {D₁ D₂ : DivisorWithCoeffs K X}
    (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) :
    IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma isCartierCombination_zero_aux {K : Type*} [DivisionRing K] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] : IsCartierCombination (0 : DivisorWithCoeffs K X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩

private lemma isCartierCombination_single_aux {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : IsQFactorial sX)
    {K : Type*} [DivisionRing K] [CharZero K] (P : Mori.PrimeDivisor X) (c : K) :
    IsCartierCombination (Finsupp.single P c : DivisorWithCoeffs K X) := by
  obtain ⟨m, hm, hC⟩ := hX.2 (Finsupp.single P 1)
  refine ⟨1, fun _ => c * (m : K)⁻¹, fun _ => (m : ℤ) • Finsupp.single P 1, fun _ => hC, ?_⟩
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  ext Q
  by_cases hQ : Q = P
  · subst hQ
    simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, mul_assoc, hm']
  · simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
      Ne.symm hQ]

/-- On a $\mathbb{Q}$-factorial normal variety every divisor with coefficients in a division ring
of characteristic zero is a combination of Cartier divisors; for $\mathbb{R}$-coefficients, every
$\mathbb{R}$-divisor is $\mathbb{R}$-Cartier. -/
@[mmp "lem_bcv_scaling_q_factorial_r_cartier"]
public theorem IsQFactorial.isCartierCombination {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : IsQFactorial sX)
    {K : Type*} [DivisionRing K] [CharZero K] (D : DivisorWithCoeffs K X) :
    IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => isCartierCombination_add_aux ha hb)
    isCartierCombination_zero_aux (fun P _ => isCartierCombination_single_aux (K := K) hX P _)

end MMP.Fourfold
