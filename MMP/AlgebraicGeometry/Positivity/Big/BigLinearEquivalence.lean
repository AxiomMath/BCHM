module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigAbsolute

/-!
# Bigness is invariant under `ℝ`-linear equivalence

Bigness of `ℝ`-divisors on a normal projective variety `X` over `ℂ` is preserved by `ℝ`-linear
equivalence: if `D` is a big `ℝ`-divisor on `X` and `D'` is an `ℝ`-divisor on `X` that is
`ℝ`-linearly equivalent to `D`, then `D'` is big.

## Main results

* `RDivisor.IsBigOver.of_rLinearlyEquivalent`: an `ℝ`-divisor `ℝ`-linearly equivalent to a big
  `ℝ`-divisor is big.

## Implementation notes

Bigness of an `ℝ`-divisor on a scheme `X` is expressed by `RDivisor.IsBigOver` along a structure
morphism `X ⟶ Spec ℂ`. Since `RDivisor.IsBigOver` includes projectivity of this morphism,
projectivity of `X` is not a separate hypothesis. Projectivity of the structure morphism, together
with normality, irreducibility, local noetherianity and compactness of `X`, makes `X` a normal
projective variety over `ℂ`: an irreducible normal scheme is integral, and a projective morphism is
separated and of finite type. Since the base field is `ℂ`, the scheme `X` lives in `Scheme.{0}`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468, arXiv:math/0610203, §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

private theorem rLinearlyEquivalent_trans_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {a b c : RDivisor X} (h1 : a.RLinearlyEquivalent b)
    (h2 : b.RLinearlyEquivalent c) : a.RLinearlyEquivalent c := by
  obtain ⟨k, r, φ, h1⟩ := h1
  obtain ⟨l, s, ψ, h2⟩ := h2
  refine ⟨k + l, Fin.append r s, Fin.append φ ψ, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← h1, ← h2]
  abel

/-- **Bigness is invariant under `ℝ`-linear equivalence.** Let `X` be a normal projective variety
over `ℂ` with structure morphism `sX`, and `D, D'` `ℝ`-divisors on `X` with `D` big and `D'`
`ℝ`-linearly equivalent to `D`. Then `D'` is big. -/
@[mmp "lem_bnv_big_linear_equivalence"]
public theorem IsBigOver.of_rLinearlyEquivalent {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    {D D' : RDivisor X} (hD : D.IsBigOver sX) (hD' : D'.RLinearlyEquivalent D) :
    D'.IsBigOver sX := by
  have hproj := hD.1
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsProper sX := AlgebraicGeometry.IsProjective.isProper hproj
  have hX : IsVariety ℂ sX :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of ℂ)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    exact { }
  obtain ⟨A, -, hA, B, hB, hlin⟩ :=
    IsBigOver.exists_isRelativelyAmple_add_nonneg hX hU (π := sX) (Category.comp_id _) hD
  exact isBigOver_of_rLinearlyEquivalent_add sX hproj hA hB
    (rLinearlyEquivalent_trans_aux hD' ((rLinearlyEquivalentOver_spec_iff sX _ _).1 hlin))

end MMP.Mori.RDivisor
