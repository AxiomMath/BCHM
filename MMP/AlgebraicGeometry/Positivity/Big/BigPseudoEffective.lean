module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig

/-!
# Big divisors are pseudo-effective

Let `X` be a normal projective variety over a field `k` and `D` a big `ℝ`-divisor on `X`. Then
`D` is pseudo-effective: for every ample `ℝ`-divisor `A` and every real `ε > 0`, the divisor
`D + ε A` is big.

## Main results

* `Mori.RDivisor.IsBigOver.isPseudoEffectiveOver`: a big `ℝ`-divisor is pseudo-effective.

## Implementation notes

[BCHM] states this for a smooth projective variety over `ℂ`. The argument (a big divisor is
`ℝ`-linearly equivalent to `ε' H + B` with `H` ample and `B ≥ 0`, and then `D + ε A` is ample plus
effective up to `ℝ`-linear equivalence) only uses normality of `X`, so the statement is made for
an integral, locally Noetherian, quasi-compact normal scheme `X` with structure morphism
`sX : X ⟶ Spec k` over any field `k`. Bigness and pseudo-effectivity are `Mori.RDivisor.IsBigOver`
and `Mori.RDivisor.IsPseudoEffectiveOver` for `sX`. Projectivity of `sX` is part of `IsBigOver`, so
it is not a separate hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Let `X` be a normal projective variety over a field `k` with structure morphism `sX`. A big
`ℝ`-divisor `D` on `X` is pseudo-effective. -/
@[mmp "lem_nak_big_pseff"]
public theorem IsBigOver.isPseudoEffectiveOver {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D : RDivisor X} (hD : D.IsBigOver sX) :
    D.IsPseudoEffectiveOver sX := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  have hH₀ : MMP.Flips.IsRelativelyAmpleCartier sX (L ⟨0, hm⟩) := hL _
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety k (𝟙 (Spec (CommRingCat.of k))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    exact { }
  obtain ⟨ε', hε', B, hB, hDB⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add (𝟙 (Spec (CommRingCat.of k))) hD hH₀
  have hDB' := (rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX _ _).1 hDB
  obtain ⟨l, s, φ, h⟩ := hDB'
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1
    (A := (ε' : ℝ) • Divisor.toRDivisor (L ⟨0, hm⟩) + ε • A) ?_ hB ?_
  · refine ⟨m + 1, Fin.cons (ε' : ℝ) (fun j => ε * r j), Fin.cons (L ⟨0, hm⟩) L,
      Nat.le_add_left 1 m, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hε'
      · simpa using mul_pos hε (hr j)
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hH₀
      · exact hL j
    · rw [hAeq, Fin.sum_univ_succ]
      simp [Finset.smul_sum, mul_smul]
  · exact ⟨l, s, φ, by rw [← h]; abel⟩

end MMP.Mori.RDivisor
