module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigSubFixedPart
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.OneAmpleTest
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubApproximation

/-!
# Removing part of the negative part keeps pseudo-effectivity

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`F ≥ 0` an `ℝ`-divisor with `coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ` of `X`, where `σ_Γ`
is Nakayama's numerical order along `Γ`. Then `D - F` is pseudo-effective.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.sub_of_coeff_le_sigma`: if `D` is pseudo-effective and
  `0 ≤ F` has every coefficient at most the numerical order of `D` along the corresponding prime
  divisor, then `D - F` is pseudo-effective.

## Implementation notes

Pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver` along the structure morphism
`sX : X ⟶ Spec ℂ`, which contains the projectivity of `sX`. The numerical order `σ_Γ(D)` is
`Mori.DivisorOver.sigma` along the divisor `(X, 𝟙_X, Γ)` over `X`,
`Mori.DivisorOver.ofPrimeDivisor`, which needs `X` to be a normal variety; a smooth variety is one,
as `IsSmoothVariety` contains `IsVariety` and `IsNormal X` is assumed. The numerical order takes
values in `[0, +∞]`, so the coefficient `coeff_Γ(F)` enters through `ENNReal.ofReal`; since `F ≥ 0`
this loses nothing.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), §III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Removing part of the negative part keeps pseudo-effectivity.** Let `X` be a smooth
projective variety over `ℂ` with structure morphism `sX`, `D` a pseudo-effective `ℝ`-divisor and
`F ≥ 0` an `ℝ`-divisor with `coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ` of `X`. Then
`D - F` is pseudo-effective. -/
@[mmp "lem_nak_sigma_subtract_pseff"]
public theorem IsPseudoEffectiveOver.sub_of_coeff_le_sigma {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D F : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) (hF : 0 ≤ F)
    (hFD : ∀ Γ : PrimeDivisor X, ENNReal.ofReal (F.coeff Γ) ≤
      (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX)
        Γ).sigma D) :
    (D - F).IsPseudoEffectiveOver sX := by
  classical
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hP : IsGrothendieckProjective sX := hD.1
  haveI : IsIntegral X := inferInstance
  obtain ⟨-, -, H, -, -, hHamp, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hP
  have hA : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hHamp, by simp⟩
  refine isPseudoEffectiveOver_of_forall_isBigOver_add_smul hA fun ε' hε' => ?_
  obtain ⟨ε, hε, -, F', hF'0, -, hF'o, -, hamp⟩ :=
    exists_approximation_of_coeff_le_sigma hXn hP hF hFD hA hε' one_pos
  have h1 : (D + ε • Divisor.toRDivisor H).IsBigOver sX := by
    simpa using hD.2 _ hA ε hε
  have h2 : (D + ε • Divisor.toRDivisor H - F').IsBigOver sX :=
    h1.sub_of_coeff_le_asymptoticOrder hF'0 hF'o
  have h3 := (isBigOver_of_isRelativelyAmple sX hP hamp).isPseudoEffectiveOver
  have h4 := h2.add_of_isPseudoEffectiveOver h3
  convert h4 using 1
  abel

end MMP.Mori.RDivisor
