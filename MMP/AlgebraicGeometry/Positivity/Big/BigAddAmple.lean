module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained

/-!
# Big plus ample is big

Let `X` be a normal projective variety over a field `k`, `D` a big `ℝ`-divisor on `X` and `H` an
ample `ℝ`-Cartier divisor on `X`. Then `D + H` is big. By Kodaira's lemma
(`RDivisor.IsBigOver.exists_rLinearlyEquivalentOver_smul_add`), `D ∼_ℝ A + B` for an ample
`ℝ`-Cartier divisor `A` and an effective `ℝ`-divisor `B`. A sum of two ample `ℝ`-Cartier divisors
is ample, so `D + H ∼_ℝ (A + H) + B` is ample plus effective, and hence big by
`RDivisor.isBigOver_of_rLinearlyEquivalent_ample_add_nonneg`.

## Main results

* `RDivisor.IsBigOver.add_of_isRelativelyAmple`: if `D` is big and `H` is ample, then `D + H` is
  big.

## Implementation notes

[BCHM] works over `ℂ`; `IsBigOver.add_of_isRelativelyAmple` is stated over an arbitrary field `k`,
since no property of `ℂ` is used. Bigness is `RDivisor.IsBigOver` along the structure morphism
`sX : X ⟶ Spec k`; `RDivisor.IsBigOver` includes projectivity of `sX`, so projectivity of `X` is
not a separate hypothesis. The normal variety `X` is a normal integral scheme; local Noetherianity
and quasi-compactness are carried as instances because divisors are stated under them, while
separatedness and finite type over `k` follow from projectivity. Ampleness of the `ℝ`-Cartier
divisor `H` is `Flips.IsRelativelyAmple sX H`: `H` is a positive real combination of ample Cartier
divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Kodaira's lemma over an arbitrary field: a big `ℝ`-divisor is `ℝ`-linearly equivalent to a
positive rational multiple of an ample Cartier divisor plus an effective `ℝ`-divisor. -/
private theorem exists_decomp_aux {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D : RDivisor X} (hD : D.IsBigOver sX) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ H : Divisor X, MMP.Flips.IsRelativelyAmpleCartier sX H ∧
      ∃ B : RDivisor X, 0 ≤ B ∧
        D.RLinearlyEquivalent ((ε : ℝ) • Divisor.toRDivisor H + B) := by
  classical
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hD.1
  haveI := hL
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  have hamp : MMP.Flips.IsRelativelyAmpleCartier sX H := by
    haveI := hHc.isInvertibleModule_divisorialSheaf
    refine ⟨hHc, fun U hU => ?_⟩
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback (sX ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
      (hrel.isAmple_preimage sX L U hU)
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety k (𝟙 (Spec (CommRingCat.of k))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    exact { }
  obtain ⟨ε, hε, B, hB, hDB⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add (𝟙 (Spec (CommRingCat.of k))) hD hamp
  exact ⟨ε, hε, H, hamp, B, hB,
    (rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX _ _).1 hDB⟩

/-- **Big plus ample is big.** Let `X` be a normal projective variety over a field `k` with
structure morphism `sX`, `D` a big `ℝ`-divisor on `X` and `H` an ample `ℝ`-Cartier divisor on
`X`. Then `D + H` is big. -/
@[mmp "lem_bnv_big_add_ample"]
public theorem IsBigOver.add_of_isRelativelyAmple {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D H : RDivisor X} (hD : D.IsBigOver sX)
    (hH : MMP.Flips.IsRelativelyAmple sX H) :
    (D + H).IsBigOver sX := by
  classical
  obtain ⟨ε, hε, H₀, hH₀, B, hB, k₁, r₁, φ₁, h₁⟩ := exists_decomp_aux hD
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨m, r, L, hm, hr, hL, hHeq⟩ := hH
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1
    (A := (ε : ℝ) • Divisor.toRDivisor H₀ + H) (E := B) ?_ hB ?_
  · refine ⟨m + 1, Fin.cons (ε : ℝ) r, Fin.cons H₀ L, Nat.le_add_left 1 m, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hε'
      · simpa using hr j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hH₀
      · exact hL j
    · rw [hHeq, Fin.sum_univ_succ]
      simp
  · refine ⟨k₁, r₁, φ₁, ?_⟩
    rw [← h₁]
    abel

end MMP.Mori.RDivisor
