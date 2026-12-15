module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained

/-!
# Big plus pseudo-effective is big

Let `X` be a normal projective variety over a field `k`, `D` a big and `D'` a pseudo-effective
`ℝ`-divisor on `X`. Then `D + D'` is big. Writing `D ∼_ℚ (1/m) H + E` with `H` ample Cartier and
`E ≥ 0` (Kodaira's lemma), the divisor `D' + (1/2m) H` is big because `D'` is pseudo-effective, so
`D' + (1/2m) H ∼_ℚ (1/m') H' + E'` likewise, and `D + D' ∼_ℝ ((1/2m) H + (1/m') H') + (E + E')` is
ample plus effective, hence big.

## Main results

* `Mori.RDivisor.IsBigOver.add_of_isPseudoEffectiveOver`: the sum of a big and a
  pseudo-effective `ℝ`-divisor is big.

## Implementation notes

[BCHM] states this for a smooth projective variety over `ℂ`; the argument only uses that `X` is
a normal projective variety, and works over an arbitrary field `k`, so the statement is made in
that generality (a smooth variety is normal). The variety `X` is an integral, locally Noetherian,
quasi-compact normal scheme with structure morphism `sX : X ⟶ Spec k`. Bigness and
pseudo-effectivity are `Mori.RDivisor.IsBigOver` and `Mori.RDivisor.IsPseudoEffectiveOver` along
`sX`; both contain the projectivity of `sX`, so projectivity of `X` is not a separate hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Kodaira's lemma over an arbitrary field: a big `ℝ`-divisor is `ℝ`-linearly equivalent to a
positive rational multiple of an ample Cartier divisor plus an effective `ℝ`-divisor. -/
private theorem exists_decomp {k : Type u} [Field k] {X : Scheme.{u}}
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

/-- **Big plus pseudo-effective is big.** Let `X` be a normal projective variety over a field
`k` with structure morphism `sX`, `D` a big and `D'` a pseudo-effective `ℝ`-divisor on `X`.
Then `D + D'` is big. -/
@[mmp "lem_nak_big_add_pseff"]
public theorem IsBigOver.add_of_isPseudoEffectiveOver {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D D' : RDivisor X} (hD : D.IsBigOver sX)
    (hD' : D'.IsPseudoEffectiveOver sX) :
    (D + D').IsBigOver sX := by
  classical
  obtain ⟨ε, hε, H, hH, B, hB, k₁, r₁, φ₁, h₁⟩ := exists_decomp hD
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hA : MMP.Flips.IsRelativelyAmple sX (((ε : ℝ) / 2) • Divisor.toRDivisor H) :=
    ⟨1, fun _ => (ε : ℝ) / 2, fun _ => H, le_rfl, fun _ => by positivity, fun _ => hH, by simp⟩
  have hbig := hD'.2 _ hA 1 one_pos
  obtain ⟨ε', hε'', H', hH', B', hB', k₂, r₂, φ₂, h₂⟩ := exists_decomp hbig
  have hε2 : (0 : ℝ) < ε' := by exact_mod_cast hε''
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1
    (A := ((ε : ℝ) / 2) • Divisor.toRDivisor H + (ε' : ℝ) • Divisor.toRDivisor H')
    (E := B + B') ?_ (add_nonneg hB hB') ?_
  · exact ⟨2, ![(ε : ℝ) / 2, (ε' : ℝ)], ![H, H'], by norm_num, fun i => by
      fin_cases i <;> simp [hε', hε2, hε'], fun i => by fin_cases i <;> simpa,
      by simp [Fin.sum_univ_succ]⟩
  · refine ⟨k₁ + k₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← h₁, ← h₂]
    module

end MMP.Mori.RDivisor
