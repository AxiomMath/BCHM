module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver

/-!
# Big over the base implies pseudo-effective over the base

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a quasi-projective variety
`U` over a field `k`, and let `D` be an `ℝ`-divisor on `X` which is big over `U`. Then `D` is
pseudo-effective over `U`.

## Main results

* `RDivisor.IsBigOver.isPseudoEffectiveOver_of_isQuasiProjectiveVariety`: an `ℝ`-divisor big
  over a quasi-projective base is pseudo-effective over it.

## Implementation notes

The statement is made over an arbitrary field `k` rather than over `ℂ`. The base `U` is
`IsQuasiProjectiveVariety k sU`; normality of `U` is not needed. The normal variety `X` is an
integral, locally Noetherian, quasi-compact normal scheme, and its structure morphism over `k` is
`π ≫ sU`. Projectivity and dominance of `π` are part of `RDivisor.IsBigOver`, so they are not
separate hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Big over `U` implies pseudo-effective over `U`.** Let `π : X ⟶ U` be a morphism from a
normal variety `X` to a quasi-projective variety `U` over a field `k`, and let `D` be an
`ℝ`-divisor on `X` big over `U` (in particular `π` is projective). Then `D` is pseudo-effective
over `U`. -/
@[mmp "lem_bcv_model_big_pseff"]
public theorem IsBigOver.isPseudoEffectiveOver_of_isQuasiProjectiveVariety {k : Type u} [Field k]
    {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU) {π : X ⟶ U} {D : RDivisor X}
    (hD : D.IsBigOver π) :
    D.IsPseudoEffectiveOver π := by
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  have hH₀ : MMP.Flips.IsRelativelyAmpleCartier π (L ⟨0, hm⟩) := hL _
  haveI := hU
  obtain ⟨ε', hε', B, hB, hDB⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add sU hD hH₀
  obtain ⟨hvar, -⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  haveI := hD.2.1
  refine isBigOver_of_rLinearlyEquivalentOver_add hvar π hD.1
    (A := (ε' : ℝ) • Divisor.toRDivisor (L ⟨0, hm⟩) + ε • A) (B := B) ?_ hB ?_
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
  · obtain ⟨k₁, l, r₁, φ, s, L₁, hL₁, h⟩ := hDB
    exact ⟨k₁, l, r₁, φ, s, L₁, hL₁, by rw [← h]; abel⟩

end MMP.Mori.RDivisor
