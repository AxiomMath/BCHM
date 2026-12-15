module
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# ℚ-linear equivalence of ℝ-divisors

Two ℝ-divisors $D$ and $D'$ on a Noetherian normal scheme $X$ are *ℚ-linearly equivalent*,
$D \sim_{\mathbb{Q}} D'$, if $D - D'$ is a finite linear combination, with rational coefficients,
of principal divisors $\operatorname{div}(\varphi)$ of units $\varphi$ of the ring $K(X)$ of
rational functions on $X$.

## Main definitions

* `RDivisor.QLinearlyEquivalent`: ℚ-linear equivalence $D \sim_{\mathbb{Q}} D'$ of ℝ-divisors.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- ℝ-divisors $D, D'$ on a Noetherian normal scheme $X$ are *ℚ-linearly equivalent*,
$D \sim_{\mathbb{Q}} D'$, if there are $k \ge 0$, rational numbers $q_1, \dots, q_k$ and units
$\varphi_1, \dots, \varphi_k$ of the ring $K(X)$ of rational functions of $X$ with
$D - D' = \sum_i q_i \operatorname{div}(\varphi_i)$. -/
@[expose, mmp "def_nak_q_linear_equivalence"]
public def RDivisor.QLinearlyEquivalent (D D' : RDivisor X) : Prop :=
  ∃ (k : ℕ) (q : Fin k → ℚ) (φ : Fin k → (RationalFunctions X)ˣ),
    D - D' = ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i))

end MMP.Mori
