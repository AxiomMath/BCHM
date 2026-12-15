module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization

/-!
# Pseudo-effectivity over a base forces dominance

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` and let `D` be an
`ℝ`-divisor on `X` which is pseudo-effective over `U`. Then `π` is dominant: since `π` is
projective and `X` is integral, there is a Cartier divisor `H` on `X` which is ample over `U`,
so `D + H` is big over `U`, and bigness over `U` includes dominance of `π`.

## Main results

* `RDivisor.IsPseudoEffectiveOver.isDominant`: a morphism along which some `ℝ`-divisor is
  pseudo-effective is dominant.

## Implementation notes

In [BCHM], `U` is also assumed to be a normal variety; the statement holds over an arbitrary
base scheme `U`, since a projective morphism from an integral scheme always carries a relatively
ample Cartier divisor, and it is stated in that generality. The hypotheses on `X` are those of
`RDivisor.IsPseudoEffectiveOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

/-- If an `ℝ`-divisor `D` on `X` is pseudo-effective over `U` along `π : X ⟶ U`, then `π` is
dominant. -/
@[mmp "lem_bcv_pseff_dominant"]
public theorem IsPseudoEffectiveOver.isDominant {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IrreducibleSpace X] [CompactSpace X] {π : X ⟶ U} {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver π) : IsDominant π := by
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hD.1
  haveI := hL
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  have hamp : MMP.Flips.IsRelativelyAmpleCartier π H := by
    haveI := hHc.isInvertibleModule_divisorialSheaf
    refine ⟨hHc, fun U hU => ?_⟩
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback (π ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
      (hrel.isAmple_preimage π L U hU)
  have hA : MMP.Flips.IsRelativelyAmple π ((1 : ℝ) • Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hamp, by simp⟩
  exact (hD.2 _ hA 1 one_pos).2.1

end RDivisor

end MMP.Mori
