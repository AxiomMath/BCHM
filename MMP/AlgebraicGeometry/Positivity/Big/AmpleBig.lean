module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig

/-!
# Ample divisors are big

Let `X` be a normal projective variety over a field `k` and `A` an ample `ℝ`-divisor on `X`.
Then `A` is big, that is, big over `Spec k` along the structure morphism of `X`. This is the
case `E = 0` of `RDivisor.isBigOver_of_rLinearlyEquivalent_ample_add_nonneg`, since
`A ∼_ℝ A + 0`.

## Main results

* `RDivisor.isBigOver_of_isRelativelyAmple`: an ample `ℝ`-divisor is big.

## Implementation notes

[BCHM] states this for a smooth projective variety over `ℂ`. Only normality of `X` is needed and
the argument works over any field `k`, so the statement is made for an integral, locally
Noetherian, quasi-compact normal scheme `X` with a projective structure morphism `sX : X ⟶ Spec k`.
Ampleness of `A` is `Flips.IsRelativelyAmple` for `sX` (a positive real combination of ample
Cartier divisors), and bigness is `RDivisor.IsBigOver` for `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Ample divisors are big.** Let `X` be a normal projective variety over a field `k` with
structure morphism `sX` and `A` an ample `ℝ`-divisor on `X`. Then `A` is big. -/
@[mmp "lem_nak_ample_big"]
public theorem isBigOver_of_isRelativelyAmple {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (hX : IsGrothendieckProjective sX) {A : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) :
    A.IsBigOver sX := by
  have h : RDivisor.RLinearlyEquivalent A (A + 0) := by
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp
  exact isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hX hA le_rfl h

end MMP.Mori.RDivisor
