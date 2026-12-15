module
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver

/-!
# Nakayama's negative part `N_σ(D)`

Let `X` be a normal projective variety over a field `k` and `D` an `ℝ`-divisor on `X`. Nakayama's
*negative part* `N_σ(D)` of `D` is an `ℝ`-divisor `N` on `X` such that `D` is pseudo-effective and
`coeff_Γ(N) = σ_Γ(D)` for every prime divisor `Γ` of `X`, where `σ_Γ(D)` is Nakayama's numerical
order of `D` along `Γ`. Since an `ℝ`-divisor is determined by its coefficients, `N_σ(D)` is unique;
for a smooth projective complex variety and a pseudo-effective `D`, `N_σ(D)` exists, since every
`σ_Γ(D)` is finite and only finitely many are nonzero. `D` has *positive part*
`P_σ(D) = D - N_σ(D)`.

## Main definitions

* `Mori.RDivisor.IsSigmaNegativePart`: `N` is Nakayama's negative part `N_σ(D)` of `D`.

## Implementation notes

`IsSigmaNegativePart D N` is a predicate on two `ℝ`-divisors `D` and `N` rather than a function of
`D`, since `N_σ(D)` is only defined for pseudo-effective `D` [BCHM, §3.3].

Nakayama's numerical order `σ_Γ(D)` is `Mori.DivisorOver.sigma` at `Γ` regarded as a divisor
`(X, 𝟙_X, Γ)` over `X` via `Mori.DivisorOver.ofPrimeDivisor`, and takes values in `[0, +∞]`.
Since `coeff_Γ(N)` is a real number, `coeff_Γ(N) = σ_Γ(D)` is stated as `N ≥ 0` and
`ENNReal.ofReal (coeff_Γ N) = σ_Γ(D)`; as `ENNReal.ofReal` is injective on `[0, ∞)`, `σ_Γ(D)` is
then finite and equal to `coeff_Γ(N)`. Pseudo-effectivity of `D` is
`Mori.RDivisor.IsPseudoEffectiveOver` relative to `sX : X ⟶ Spec k` and requires `X` to be
projective.

[BCHM, §3.3] defines `N_σ(D)` for a smooth variety `X` over `ℂ`, while `IsSigmaNegativePart` and
`Mori.DivisorOver.sigma` are stated for a normal variety `X` over a field `k`. Normal varieties
include smooth varieties, since `IsSmoothVariety k sX` provides `IsVariety k sX`.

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

/-- An `ℝ`-divisor `N` on a normal variety `X` over `k` is Nakayama's *negative part* `N_σ(D)` of
an `ℝ`-divisor `D` if `D` is pseudo-effective and the coefficient of `N` along every prime divisor
`Γ` of `X` is Nakayama's numerical order `σ_Γ(D)`; in particular every `σ_Γ(D)` is finite and
`N ≥ 0`. -/
@[mmp "def_nak_n_sigma"]
public structure IsSigmaNegativePart (D N : RDivisor X) : Prop where
  /-- `D` is pseudo-effective. -/
  isPseudoEffectiveOver : D.IsPseudoEffectiveOver sX
  /-- `N` is effective: its coefficients are the real numbers `σ_Γ(D) ≥ 0`. -/
  nonneg : 0 ≤ N
  /-- The coefficient of `N` along a prime divisor `Γ` is the numerical order `σ_Γ(D)`. -/
  ofReal_coeff : ∀ Γ : PrimeDivisor X, ENNReal.ofReal (N.coeff Γ) =
    (DivisorOver.ofPrimeDivisor k (⟨inferInstance, inferInstance⟩ : IsNormalVariety k sX) Γ).sigma D

end MMP.Mori.RDivisor

end
