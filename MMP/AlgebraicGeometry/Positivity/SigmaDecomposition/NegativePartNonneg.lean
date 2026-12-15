module
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart

/-!
# The negative part `N_σ(D)` is effective

Let `X` be a normal projective variety over a field `k` and `D` a pseudo-effective `ℝ`-divisor on
`X`. The negative part `N = N_σ(D)` of Nakayama's σ-decomposition is effective: its coefficient
along a prime divisor `Γ` is the numerical order `σ_Γ(D)`, a limit of asymptotic orders, which
are nonnegative.

## Main results

* `Mori.RDivisor.nonneg_of_isSigmaNegativePart`: if `N = N_σ(D)` then `N ≥ 0`.

## Implementation notes

Nakayama states this for a smooth projective variety over `ℂ`. The statement is made in the setting
of `Mori.RDivisor.IsSigmaNegativePart`, a normal variety over an arbitrary field `k`; a smooth
complex variety is one, as `IsSmoothVariety ℂ sX` provides `IsVariety ℂ sX`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **The negative part is effective.** Let `X` be a normal projective variety over a field `k`
with structure morphism `sX`, and `D`, `N` `ℝ`-divisors on `X` with `N = N_σ(D)`. Then
`N ≥ 0`. -/
@[mmp "lem_nak_n_sigma_effective"]
public theorem nonneg_of_isSigmaNegativePart {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D N : RDivisor X} (h : D.IsSigmaNegativePart sX N) : 0 ≤ N :=
  h.nonneg

end MMP.Mori.RDivisor
