module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.NefPlusAmple

/-!
# Nef divisors are pseudo-effective

Let `X` be a smooth projective variety over `ℂ` and `L` a nef `ℝ`-divisor on `X`. Then `L` is
pseudo-effective: for every ample `ℝ`-divisor `A` and every `ε > 0`, the divisor `ε A` is ample,
so `L + ε A` is ample by `Flips.IsRelativelyNef.isRelativelyAmple_add` and therefore big by
`Mori.RDivisor.isBigOver_of_isRelativelyAmple`.

## Main results

* `Mori.RDivisor.isPseudoEffectiveOver_of_isRelativelyNef`: a nef `ℝ`-divisor on a smooth
  projective complex variety is pseudo-effective.

## Implementation notes

The variety `X` is a smooth variety over `ℂ` with structure morphism `sX : X ⟶ Spec ℂ`, which is
projective (`IsGrothendieckProjective sX`). Nefness is `Flips.IsRelativelyNef` for `sX` over the
point `Spec ℂ`, and pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver` for `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Nef divisors are pseudo-effective.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX` and `L` a nef `ℝ`-divisor on `X`. Then `L` is pseudo-effective. -/
@[mmp "lem_nud_nef_pseff"]
public theorem isPseudoEffectiveOver_of_isRelativelyNef {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    [IrreducibleSpace X] [CompactSpace X] (hX : IsGrothendieckProjective sX) {L : RDivisor X}
    (hL : Flips.IsRelativelyNef ℂ sX sX L) :
    L.IsPseudoEffectiveOver sX := by
  haveI : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := inferInstance
  refine ⟨hX, fun A hA ε hε => ?_⟩
  have hεA : Flips.IsRelativelyAmple sX (ε • A) := by
    obtain ⟨m, r, L', hm, hr, hL', rfl⟩ := hA
    exact ⟨m, fun j => ε * r j, L', hm, fun j => mul_pos hε (hr j), hL', by
      rw [Finset.smul_sum]; simp [smul_smul]⟩
  exact isBigOver_of_isRelativelyAmple sX hX
    (Flips.IsRelativelyNef.isRelativelyAmple_add hX hL hεA)

end MMP.Mori.RDivisor
