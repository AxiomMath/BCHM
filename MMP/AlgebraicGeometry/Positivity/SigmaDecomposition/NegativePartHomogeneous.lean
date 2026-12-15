module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Smul
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderHomogeneous

/-!
# Homogeneity of the negative part $N_σ$

Let $X$ be a smooth projective variety over $ℂ$, $D$ an $ℝ$-divisor on $X$ with negative part
$N = N_σ(D)$, and $t > 0$ a real number. Then $t N = N_σ(t D)$: the divisor $t D$ is again
pseudo-effective, and for every prime divisor $Γ$ of $X$ the numerical order is positively
homogeneous, $σ_Γ(t D) = t σ_Γ(D) = t \operatorname{mult}_Γ(N) = \operatorname{mult}_Γ(t N)$.

## Main results

* `RDivisor.IsSigmaNegativePart.smul`: if $N = N_σ(D)$ and $t > 0$, then $t N = N_σ(t D)$.

## Implementation notes

The negative part is the predicate `RDivisor.IsSigmaNegativePart` on the pair $(D, N)$, so the
identity $t N = N_σ(t D)$ is stated as `(t • D).IsSigmaNegativePart sX (t • N)`. Varieties are over
$ℂ$, so `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`; smoothness is
`AlgebraicGeometry.IsSmoothVariety ℂ sX`, which provides the `AlgebraicGeometry.IsVariety` instance
the predicate is stated under.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, III.1
* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Homogeneity of the negative part.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `D` an `ℝ`-divisor on `X` with negative part `N = N_σ(D)` and `t > 0`.
Then `t • N = N_σ(t • D)`. -/
@[mmp "lem_nak_n_sigma_homogeneous"]
public theorem IsSigmaNegativePart.smul {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {D N : RDivisor X} (h : D.IsSigmaNegativePart sX N) {t : ℝ} (ht : 0 < t) :
    (t • D).IsSigmaNegativePart sX (t • N) := by
  refine ⟨h.1.smul ht, smul_nonneg ht.le h.2, fun Γ => ?_⟩
  have := h.3 Γ
  rw [DivisorOver.sigma_smul _ h.1 ht, ← this]
  simp [ENNReal.ofReal_mul ht.le]

end MMP.Mori.RDivisor
