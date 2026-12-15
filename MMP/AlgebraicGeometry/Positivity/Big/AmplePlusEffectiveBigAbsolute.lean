module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# Ample plus effective is big

For a normal projective variety `X` over a field `k` with structure morphism `X ⟶ Spec k`, an
ample `ℝ`-Cartier divisor `A` on `X`, an `ℝ`-divisor `B ≥ 0` and an `ℝ`-divisor `D` with
`D ∼_ℝ A + B`, the divisor `D` is big over `Spec k`.

## Main results

* `Mori.RDivisor.isBigOver_of_rLinearlyEquivalent_add`: `D ∼_ℝ A + B` with `A` ample and `B ≥ 0`
  implies that `D` is big.

## Implementation notes

[BCHM] works with varieties over `ℂ`; here `k` is an arbitrary field. The variety `X` is an
integral, locally Noetherian, quasi-compact normal scheme with a projective structure morphism
`sX : X ⟶ Spec k`; projectivity makes `sX` separated and of finite type, so `X` is a normal
projective variety. Ampleness of `A` is `Flips.IsRelativelyAmple` for `sX`, and bigness is
`Mori.RDivisor.IsBigOver` for `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Ample plus effective is big.** Let `X` be a normal projective variety over a field `k`
with structure morphism `sX`, `A` an ample `ℝ`-Cartier divisor, `B ≥ 0` an `ℝ`-divisor and `D`
an `ℝ`-divisor with `D ∼_ℝ A + B`. Then `D` is big. -/
@[mmp "lem_bfd_ample_plus_effective_big_absolute"]
public theorem isBigOver_of_rLinearlyEquivalent_add {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (hX : IsGrothendieckProjective sX) {A B D : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) (hB : 0 ≤ B) (hD : D.RLinearlyEquivalent (A + B)) :
    D.IsBigOver sX := by
  have hU : AlgebraicGeometry.IsVariety k (𝟙 (Spec (CommRingCat.of k))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsDominant sX := by
    refine ⟨?_⟩
    have : Function.Surjective sX := by
      intro y
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      refine ⟨x, ?_⟩
      exact Subsingleton.elim _ _
    exact this.denseRange
  have hD' : D.RLinearlyEquivalentOver sX (A + B) :=
    (rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX D (A + B)).2 hD
  exact isBigOver_of_rLinearlyEquivalentOver_add hU sX hX hA hB hD'

end MMP.Mori.RDivisor
