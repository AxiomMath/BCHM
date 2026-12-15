module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.PositivePart
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartSub

/-!
# The positive part of Nakayama's σ-decomposition has no negative part

Let `X` be a smooth projective variety over `ℂ` and `D` an `ℝ`-divisor on `X` with negative part
`N = N_σ(D)`. Then the positive part `P_σ(D) = D - N` has negative part `0`, that is
`N_σ(P_σ(D)) = 0`.

Since `0 ≤ N`, subtracting from `D` a divisor `F` with `0 ≤ F ≤ N` lowers the negative part by
`F` (`RDivisor.IsSigmaNegativePart.sub`); taking `F = N` gives `N_σ(D - N) = N - N = 0`.

## Main results

* `RDivisor.IsSigmaPositivePart.isSigmaNegativePart_zero`: if `P = P_σ(D)`, then `0 = N_σ(P)`.

## Implementation notes

`P = P_σ(D)` is the predicate `RDivisor.IsSigmaPositivePart`, which says `P = D - N` for some
`N` with `N = N_σ(D)`; the statement therefore covers the positive part formed with any such `N`.
Given `hN : D.IsSigmaNegativePart sX N`, the positive part formed with `N` is
`⟨N, hN, rfl⟩ : D.IsSigmaPositivePart sX (D - N)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **The positive part has no negative part.** Let `X` be a smooth projective variety over `ℂ`
and `D` an `ℝ`-divisor on `X`. If `P = P_σ(D)` is the positive part of `D`, then `0 = N_σ(P)`. -/
@[mmp "lem_nak_n_sigma_of_p_sigma"]
public theorem IsSigmaPositivePart.isSigmaNegativePart_zero {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D P : RDivisor X} (h : D.IsSigmaPositivePart sX P) :
    P.IsSigmaNegativePart sX 0 := by
  obtain ⟨N, hN, rfl⟩ := h
  simpa using hN.sub hN.nonneg le_rfl

end MMP.Mori.RDivisor

end
