module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# A big divisor is ample plus effective

Every big ℝ-divisor on a normal projective complex variety is ℝ-linearly equivalent to the sum of a
positive rational multiple of an ample Cartier divisor and an effective ℝ-divisor.

## Main results

* `Mori.RDivisor.IsBigOver.exists_rLinearlyEquivalent_smul_add_nonneg`: a big ℝ-divisor on a normal
  projective complex variety is ℝ-linearly equivalent to the sum of a positive rational multiple of
  an ample Cartier divisor and an effective ℝ-divisor.

## Implementation notes

Varieties are over ℂ, so the underlying scheme lives in universe zero. A variety is a scheme with a
structure morphism to `Spec ℂ` satisfying `Mori.IsVariety`. Normality, local Noetherianity,
quasi-compactness and irreducibility of the scheme are instance arguments, since
`Mori.RDivisor.IsBigOver` and `Flips.IsRelativelyAmpleCartier` are stated under these instances.
Bigness is `Mori.RDivisor.IsBigOver` along the structure morphism, which includes its projectivity,
so projectivity of the variety is not a separate hypothesis. Ampleness is
`Flips.IsRelativelyAmpleCartier` along the structure morphism, which includes being Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(7)][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **A big divisor is ample plus effective.** Let `X` be a normal projective variety over `ℂ`
with structure morphism `sX` and `D` a big `ℝ`-divisor on `X` (big over `Spec ℂ` along `sX`).
Then there are a rational `ε > 0`, an ample Cartier divisor `H` and an `ℝ`-divisor `B ≥ 0` with
`D ∼_ℝ ε H + B`. -/
@[mmp "lem_bfd_big_ample_plus_effective_absolute"]
public theorem IsBigOver.exists_rLinearlyEquivalent_smul_add_nonneg {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IrreducibleSpace X] (hX : IsVariety ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ H : Divisor X, MMP.Flips.IsRelativelyAmpleCartier sX H ∧
      ∃ B : RDivisor X, 0 ≤ B ∧
        D.RLinearlyEquivalent ((ε : ℝ) • Divisor.toRDivisor H + B) := by
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hpt : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }, inferInstance⟩
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hX, inferInstance⟩
  have hproj := hD.1
  haveI : IsProper sX := AlgebraicGeometry.IsProjective.isProper hproj
  obtain ⟨H, hH⟩ : ∃ L : Divisor X, MMP.Flips.IsRelativelyAmpleCartier sX L :=
    (MMP.Flips.relativelyAmple_basics sX (𝟙 _) hXn hpt sX (Category.comp_id _)).1 hproj
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of ℂ)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    exact { }
  obtain ⟨ε, hε, B, hB, hDB⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add (𝟙 (Spec (CommRingCat.of ℂ))) hD hH
  exact ⟨ε, hε, H, hH, B, hB,
    (rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX _ _).1 hDB⟩

end MMP.Mori.RDivisor

end
