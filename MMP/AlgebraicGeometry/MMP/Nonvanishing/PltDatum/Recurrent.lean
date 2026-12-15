module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel

/-!
# Recurrent germs of a plt datum

Let `D : BCHM.NonvanishingPltDatum sX n K S B A₀` be a plt datum `(σ, ρ, H, α, A, φ₁, …, φ_l)` for
`(X, S, B, A₀)`, where `X` is a smooth projective variety of dimension `n + 1` with canonical
divisor `K`. Its family consists of the pairs `(B', t)` with `B'` supported on the components of
`B`, `0 < t ≤ 1` and `‖B' - B‖ < α t`, and `Δ(B', t) = S + A + B' + t H`. An index `i` is
*recurrent* if for every `δ > 0` there are a member `(B', t)` of the family with `t < δ` and a log
terminal model `ψ` of `K_X + Δ(B', t)` which agrees with `φᵢ` near `S`.

## Main definitions

* `BCHM.NonvanishingPltDatum.IsRecurrent`: the index `i` is recurrent.

## Implementation notes

As in `BCHM.NonvanishingPltDatum`, the family is not a separate object: membership of `(B', t)` is
the inclusion of the support of `B'` in that of `B`, `t ≤ 1` and `‖B' - B‖ < α * t`, where the norm
is `Mori.DivisorWithCoeffs.supNorm`. The condition `0 < t` is omitted, since it follows from the
last one and `α > 0`. The boundary `Δ(B', t)` is the divisor `S + A + B' + t • H`, with `S` written
`Finsupp.single S 1`. The log terminal model is `BCHM.RationalMap.IsLogTerminalModel` over
`Spec k`, so the morphisms to the base are the structure morphisms, in dimension `n + 1`.

Agreement of `ψ` with `φᵢ` near `S` is `BCHM.RationalMap.AgreesNear (φ i) ψ S`. It composes
rational maps out of `Yᵢ`, and so needs `Yᵢ` nonempty and `φᵢ` dominant; these hold for a
birational contraction onto a normal variety, and are stated alongside the agreement.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- An index `i` of a plt datum `D` is *recurrent* if for every `δ > 0` there are a member
`(B', t)` of the family of `D` (that is, `B'` supported on the components of `B`, `t ≤ 1` and
`‖B' - B‖ < α t`) with `t < δ`, and a log terminal model `ψ : X ⤏ Z` of
`K + S + A + B' + t H` which agrees with `φᵢ` near `S`. -/
@[mmp "def_bnv_plt_recurrent"]
public def IsRecurrent {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ}
    {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) (i : Fin D.l) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (B' : RDivisor X) (t : ℝ), B'.support ⊆ B.support ∧ t ≤ 1 ∧
    DivisorWithCoeffs.supNorm (B' - B) < D.α * t ∧ t < δ ∧
    ∃ (Z : Scheme.{u}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (sZ : Z ⟶ Spec (.of k))
      (ψ : X.RationalMap Z),
      RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
        (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ ∧
      ∃ (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
        RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ))

end MMP.BCHM.NonvanishingPltDatum

end
