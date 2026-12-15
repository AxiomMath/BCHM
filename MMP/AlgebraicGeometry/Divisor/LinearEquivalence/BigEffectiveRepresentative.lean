module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.AmpleEffectiveRepresentative

/-!
# A big `ℝ`-divisor is `ℝ`-linearly equivalent to an effective one

Let `X` be a normal projective variety over a field `k` and `D` a big `ℝ`-divisor on `X`. Then
there is an effective `ℝ`-divisor `D' ≥ 0` with `D ∼_ℝ D'`. By Kodaira's lemma `D ∼_ℝ A + B` with
`A` ample and `B ≥ 0`; an ample divisor is `ℝ`-linearly equivalent to an effective one,
`A ∼_ℝ A' ≥ 0`, and `D' = A' + B` works.

## Main results

* `Mori.RDivisor.IsBigOver.exists_nonneg_rLinearlyEquivalent`: a big `ℝ`-divisor is `ℝ`-linearly
  equivalent to an effective `ℝ`-divisor.

## Implementation notes

Birkar, Cascini, Hacon and McKernan work over `ℂ`; the argument uses no property of `ℂ`, so the
base field `k` is arbitrary. The variety `X` is an integral, locally Noetherian, quasi-compact
normal scheme with structure morphism `sX : X ⟶ Spec k`. Bigness is `Mori.RDivisor.IsBigOver` along
`sX`; it contains the projectivity of `sX`, so projectivity of `X` is not a separate hypothesis.
Effectivity of `D'` is `0 ≤ D'`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **A big divisor is `ℝ`-linearly equivalent to an effective one.** Let `X` be a normal
projective variety over a field `k` with structure morphism `sX` and `D` a big `ℝ`-divisor on `X`.
Then there is an `ℝ`-divisor `D' ≥ 0` with `D ∼_ℝ D'`. -/
@[mmp "lem_bnv_big_effective"]
public theorem IsBigOver.exists_nonneg_rLinearlyEquivalent {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D : RDivisor X} (hD : D.IsBigOver sX) :
    ∃ D' : RDivisor X, 0 ≤ D' ∧ D.RLinearlyEquivalent D' := by
  classical
  haveI : IsNormal (Spec (CommRingCat.of k)) := isNormal_spec_of_isIntegrallyClosed _
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety k (𝟙 (Spec (CommRingCat.of k))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    exact { }
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hD.1
  haveI := hL
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  have hamp : MMP.Flips.IsRelativelyAmpleCartier sX H := by
    haveI := hHc.isInvertibleModule_divisorialSheaf
    refine ⟨hHc, fun U hU => ?_⟩
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback (sX ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
      (hrel.isAmple_preimage sX L U hU)
  obtain ⟨ε, hε, B, hB, hlin⟩ :=
    IsBigOver.exists_rLinearlyEquivalentOver_smul_add (𝟙 (Spec (CommRingCat.of k))) hD hamp
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hA : MMP.Flips.IsRelativelyAmple sX ((ε : ℝ) • Divisor.toRDivisor H) :=
    ⟨1, fun _ => (ε : ℝ), fun _ => H, le_rfl, fun _ => hε', fun _ => hamp, by simp⟩
  obtain ⟨H', hH', hHH'⟩ := MMP.Flips.IsRelativelyAmple.exists_nonneg_rLinearlyEquivalent hA
  refine ⟨H' + B, add_nonneg hH' hB, ?_⟩
  have h1 := (rLinearlyEquivalentOver_spec_iff sX _ _).1 hlin
  obtain ⟨n, r, φ, h⟩ := h1
  obtain ⟨n', r', φ', h'⟩ := hHH'
  refine ⟨n + n', Fin.append r r', Fin.append φ φ', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← h, ← h']
  abel

end MMP.Mori.RDivisor
