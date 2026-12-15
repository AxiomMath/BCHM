module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# ℝ-linear equivalence of ℝ-divisors

Two ℝ-divisors $D$ and $D'$ on a Noetherian normal scheme $X$ are *ℝ-linearly equivalent*,
$D \sim_{\mathbb{R}} D'$, if $D - D'$ is a finite linear combination, with real coefficients, of
principal divisors $\operatorname{div}(\varphi)$ of units $\varphi$ of the ring $K(X)$ of rational
functions on $X$.

## Main definitions

* `RDivisor.RLinearlyEquivalent`: ℝ-linear equivalence $D \sim_{\mathbb{R}} D'$ of ℝ-divisors.

## Implementation notes

The empty linear combination is allowed, so $D \sim_{\mathbb{R}} D$ for every ℝ-divisor $D$.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- ℝ-divisors $D, D'$ on a Noetherian normal scheme $X$ are *ℝ-linearly equivalent*,
$D \sim_{\mathbb{R}} D'$, if there are $k \ge 0$, real numbers $r_1, \dots, r_k$ and units
$\varphi_1, \dots, \varphi_k$ of `RationalFunctions X` with
$D - D' = \sum_i r_i \operatorname{div}(\varphi_i)$, where $\operatorname{div}(\varphi_i)$ is
`principalDivisor φᵢ`. -/
@[expose, mmp "def_voc_r_linear_equivalence"]
public def RDivisor.RLinearlyEquivalent (D D' : RDivisor X) : Prop :=
  ∃ (k : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ),
    D - D' = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))

end MMP.Mori
