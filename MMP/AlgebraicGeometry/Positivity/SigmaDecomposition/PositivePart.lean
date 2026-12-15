module
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart

/-!
# The positive part `P_σ(D)` of Nakayama's σ-decomposition

Let `X` be a normal projective variety over a field `k` and `D` a pseudo-effective `ℝ`-divisor on
`X` with negative part `N = N_σ(D)`, the `ℝ`-divisor whose coefficient along each prime divisor
`Γ` is Nakayama's numerical order `σ_Γ(D)`. The *positive part* of `D` is `P_σ(D) = D - N_σ(D)`,
so that `D = P_σ(D) + N_σ(D)` is the σ-decomposition of `D`.

## Main definitions

* `RDivisor.IsSigmaPositivePart`: the `ℝ`-divisor `P` is the positive part `P_σ(D)` of `D`.

## Implementation notes

`RDivisor.IsSigmaPositivePart` is a predicate on the pair `(D, P)` rather than a function of `D`:
`P = P_σ(D)` means that `P = D - N` for an `ℝ`-divisor `N` satisfying
`RDivisor.IsSigmaNegativePart`, that is, `N = N_σ(D)`. In particular `D` is then pseudo-effective.
Since `N_σ(D)` is unique when it exists, so is `P_σ(D)`.

In [BCHM] and [Nakayama2004], `X` is a smooth variety over `ℂ`; here `X` is a normal variety over
an arbitrary field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsVariety k sX]
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- An `ℝ`-divisor `P` on a normal variety `X` over `k` is the positive part of the
σ-decomposition of an `ℝ`-divisor `D` if `P = D - N` for an `ℝ`-divisor `N` satisfying
`D.IsSigmaNegativePart sX N`. -/
@[mmp "def_nak_p_sigma"]
public abbrev IsSigmaPositivePart (D P : RDivisor X) : Prop :=
  ∃ N : RDivisor X, D.IsSigmaNegativePart sX N ∧ P = D - N

end MMP.Mori.RDivisor

end
