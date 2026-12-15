module
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.NefPseudoEffective

/-!
# Nef divisors have no negative part

Let `X` be a smooth projective complex variety and `L` a nef `ℝ`-divisor on `X`. Then `L` is
pseudo-effective and Nakayama's numerical order `σ_Γ(L)` vanishes along every prime divisor `Γ`
of `X`, so Nakayama's negative part `N_σ(L)`, the `ℝ`-divisor with coefficients `σ_Γ(L)`, is zero.

## Main results

* `Mori.RDivisor.isSigmaNegativePart_zero_of_isRelativelyNef`: `N_σ(L) = 0` for a nef `ℝ`-divisor
  `L`.

## Implementation notes

The variety `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`; smoothness is
`AlgebraicGeometry.IsSmoothVariety ℂ sX` and projectivity is `IsGrothendieckProjective sX`.
Nefness is `Flips.IsRelativelyNef` over the point, that is relative to `sX` itself. The equation
`N_σ(L) = 0` is the predicate `Mori.RDivisor.IsSigmaNegativePart` applied to the pair `(L, 0)`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Nef divisors have no negative part.** Let `X` be a smooth projective complex variety with
structure morphism `sX`, and `L` a nef `ℝ`-divisor on `X`. Then `N_σ(L) = 0`. -/
@[mmp "lem_nud_nef_negative_part"]
public theorem isSigmaNegativePart_zero_of_isRelativelyNef {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (hX : IsGrothendieckProjective sX) {L : RDivisor X}
    (hL : Flips.IsRelativelyNef ℂ sX sX L) :
    IsSigmaNegativePart sX L 0 := by
  haveI : IsVariety ℂ sX := inferInstance
  haveI : IrreducibleSpace X := inferInstance
  refine ⟨isPseudoEffectiveOver_of_isRelativelyNef sX hX hL, le_rfl, fun Γ => ?_⟩
  have h0 : ENNReal.ofReal ((0 : RDivisor X).coeff Γ) = 0 := by simp
  refine h0.trans (le_antisymm bot_le (iSup₂_le fun A hA => ?_))
  exact le_of_eq (DivisorOver.asymptoticOrder_eq_zero_of_isRelativelyAmple hX _
    (Flips.IsRelativelyNef.isRelativelyAmple_add hX hL hA))

end MMP.Mori.RDivisor
