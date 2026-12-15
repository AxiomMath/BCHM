module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization

/-!
# Big over the base is ample plus effective

Let `π : X ⟶ U` be a projective morphism from a normal complex variety `X` to a quasi-projective
complex variety `U`, and let `D` be an `ℝ`-divisor on `X` which is big over `U`. Then
`D ∼_{ℝ,U} A + B` for a `π`-ample `ℚ`-Cartier `ℚ`-divisor `A` and an effective `ℝ`-divisor `B`.

## Main results

* `Mori.RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg`: an `ℝ`-divisor big over `U`
  is `ℝ`-linearly equivalent over `U` to the sum of a `π`-ample `ℚ`-Cartier `ℚ`-divisor and an
  effective `ℝ`-divisor.

## Implementation notes

Varieties are over `ℂ`, so the schemes live in `Scheme.{0}`. The variety `X` is
`Mori.IsVariety ℂ sX`, with normality, local Noetherianity, quasi-compactness and irreducibility
as instance arguments; all of them hold for a normal variety. The base `U` is
`Mori.IsQuasiProjectiveVariety ℂ sU`, and `π` is a morphism over `ℂ`. The base `U` is not required
to be normal. Projectivity of `π` is part of `Mori.RDivisor.IsBigOver`. The `ℚ`-divisor `A` is
`π`-ample in the sense of `Flips.IsRelativelyAmple` applied to its image
`Mori.QDivisor.toRDivisor A`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(7)][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Big over `U` implies ample plus effective.** Let `π : X ⟶ U` be a morphism over `ℂ` from
a normal complex variety `X` to a quasi-projective complex variety `U`, and let `D` be an
`ℝ`-divisor on `X` big over `U` (in particular `π` is projective). Then there are a `π`-ample
`ℚ`-Cartier `ℚ`-divisor `A` and an `ℝ`-divisor `B ≥ 0` with `D ∼_{ℝ,U} A + B`. -/
@[mmp "lem_bpr_big_ample_plus_effective"]
public theorem IsBigOver.exists_isRelativelyAmple_add_nonneg {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] [IrreducibleSpace X] (hX : IsVariety ℂ sX)
    (hU : IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX) {D : RDivisor X}
    (hD : D.IsBigOver π) :
    ∃ A : QDivisor X, A.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor A) ∧
      ∃ B : RDivisor X, 0 ≤ B ∧ D.RLinearlyEquivalentOver π (QDivisor.toRDivisor A + B) := by
  classical
  haveI := hU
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
  obtain ⟨ε, hε, B, hB, hlin⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add sU hD hamp
  have hAR : QDivisor.toRDivisor (ε • Divisor.toQDivisor H) =
      (ε : ℝ) • Divisor.toRDivisor H := by
    ext E
    simp
  refine ⟨ε • Divisor.toQDivisor H, ?_, ?_, B, hB, ?_⟩
  · refine ⟨(ε.den : ℤ), by exact_mod_cast ε.den_nz, ε.num • H, ?_, hHc.zsmul _⟩
    ext E
    have h := Rat.mul_den_eq_num ε
    simp only [map_zsmul, Finsupp.smul_apply, Divisor.coeff_toQDivisor]
    simp
    rw [← h]
    ring
  · rw [hAR]
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    exact ⟨1, fun _ => (ε : ℝ), fun _ => H, le_rfl, fun _ => hε', fun _ => hamp, by simp⟩
  · rw [hAR]
    exact hlin

end MMP.Mori.RDivisor

end
