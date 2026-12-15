module
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigAbsolute

/-!
# A divisor `ℝ`-linearly equivalent to ample plus effective is big

Let `X` be a normal projective variety over a field `k`, `A` an ample `ℝ`-divisor and `E ≥ 0` an
effective `ℝ`-divisor on `X`, and `D` an `ℝ`-divisor with `D ∼_ℝ A + E`. Then `D` is big, that is,
big over `Spec k` along the structure morphism of `X`.

## Main results

* `Mori.RDivisor.isBigOver_of_rLinearlyEquivalent_ample_add_nonneg`: `D ∼_ℝ A + E` with `A` ample
  and `E ≥ 0` implies that `D` is big.

## Implementation notes

The variety `X` is an integral, locally Noetherian, quasi-compact normal scheme with a projective
structure morphism `sX : X ⟶ Spec k` over an arbitrary field `k`. Ampleness of `A` is
`Flips.IsRelativelyAmple` for `sX` (a positive real combination of ample Cartier divisors), and
bigness is `Mori.RDivisor.IsBigOver` for `sX`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Let `X` be a normal projective variety over a field `k` with structure morphism `sX`, `A` an
ample `ℝ`-divisor, `E ≥ 0` an effective `ℝ`-divisor and `D` an `ℝ`-divisor with `D ∼_ℝ A + E`. Then
`D` is big. -/
@[mmp "lem_nak_big_of_ample_plus_effective"]
public theorem isBigOver_of_rLinearlyEquivalent_ample_add_nonneg {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (hX : IsGrothendieckProjective sX) {A E D : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) (hE : 0 ≤ E) (hD : D.RLinearlyEquivalent (A + E)) :
    D.IsBigOver sX :=
  isBigOver_of_rLinearlyEquivalent_add sX hX hA hE hD

end MMP.Mori.RDivisor
