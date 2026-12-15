module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyExceptional

/-!
# Log terminal models that do not contract a prime divisor

Let `X` be a smooth projective complex variety of dimension `n + 1`, with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`. Let `S` be a prime divisor of `X`, `B` an ℝ-divisor
and `A₀` a ℚ-divisor on `X`, and let `D : BCHM.NonvanishingPltDatum sX n K S B A₀` be a plt datum
for `(X, S, B, A₀)`. One of the conditions on `D` is `σ_S(K + S + A₀ + B) = 0`, where `σ_S` is the
numerical order of vanishing along `S`. The data of `D` include ample ℚ-divisors `A ∼_ℚ A₀` and `H`
on `X` and a real number `α` with `0 < α ≤ 1` such that `H + v` is ample for every ℝ-divisor `v`
supported on the components of `B` with `‖v‖ < α`, where `‖v‖` is the maximum absolute value of the
coefficients of `v`. Let `B'` be an ℝ-divisor supported on the components of `B` and `t > 0` a real
number with `‖B' - B‖ < α t`, and write `Δ(B', t) = S + A + B' + t H`. Let `Z` be a normal complex
variety and `ψ : X ⤏ Z` a log terminal model of `K + Δ(B', t)`. Then the prime divisor `S` is not
`ψ`-exceptional: the birational transform `ψ_* S` is nonzero.

## Main results

* `BCHM.NonvanishingPltDatum.transformDivisor_single_ne_zero_of_isLogTerminalModel`: a log terminal
  model `ψ` of `K + Δ(B', t)` has `ψ_* S ≠ 0`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`. The
ℚ-divisors `A` and `H` and the real number `α` are `D.A`, `D.H` and `D.α`. The norm `‖v‖` is
`Mori.DivisorWithCoeffs.supNorm v`, and the boundary `Δ(B', t)` is the ℝ-divisor
`Finsupp.single S 1 + A + B' + t • H`, with `A` and `H` regarded as ℝ-divisors. That `B'` is
supported on the components of `B` is written `B'.support ⊆ B.support`. A log terminal model is
`BCHM.RationalMap.IsLogTerminalModel` over `Spec ℂ`, with respect to `sX` and the structure
morphism `sZ : Z ⟶ Spec ℂ`, in dimension `n + 1`. The birational transform `ψ_*` is
`Mori.RationalMap.transformDivisor`, and a prime divisor `P` is `ψ`-exceptional when `ψ_* P = 0`.
The numerical order `σ_S` is `Mori.DivisorOver.sigma` along `S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- Let `D` be a plt datum for `(X, S, B, A₀)` on a smooth projective complex variety `X` of
dimension `n + 1` with canonical divisor `K`, and let `A = D.A`, `H = D.H` and `α = D.α`. If `B'`
is supported on the components of `B`, `0 < t` and `‖B' - B‖ < α t`, and `ψ : X ⤏ Z` is a log
terminal model of `K + S + A + B' + t H`, then `ψ_* S ≠ 0`. -/
@[mmp "lem_bnv_plt_family_s_survives"]
public theorem transformDivisor_single_ne_zero_of_isLogTerminalModel {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht : 0 < t)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ) :
    Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) ≠ 0 := by
  intro h
  have h1 := D.sigma_pos_of_transformDivisor_eq_zero hB' hB'B hψ S h
  have h2 := D.sigma_eq_zero
  rw [h2] at h1
  exact lt_irrefl _ h1

end MMP.BCHM.NonvanishingPltDatum
