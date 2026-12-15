module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Closedness of the pseudo-effective locus in a finite family of divisors

Let `π : X ⟶ U` be a morphism of normal complex varieties with `U` quasi-projective, let `D₀` be
an `ℝ`-divisor on `X`, and let `D i`, for `i` in a finite type `ι`, be `ℝ`-Cartier divisors on
`X`. Then the set of `t : ι → ℝ` for which `D₀ + ∑ i, t i • D i` is pseudo-effective over `U` is
closed in `ι → ℝ`.

## Main results

* `RDivisor.isClosed_setOf_isPseudoEffectiveOver_add_sum_smul`: the set of
  `t : ι → ℝ` with `D₀ + ∑ i, t i • D i` pseudo-effective over `U` is closed.

## Implementation notes

The parameter space `ι → ℝ` carries the product topology. Each `D i` is `ℝ`-Cartier
(`Flips.IsCartierCombination`), while `D₀` is an arbitrary `ℝ`-divisor. Pseudo-effectivity
over `U` includes projectivity of `π`, so the set is empty when `π` is not projective;
quasi-projectivity of `X` follows from projectivity of `π` and quasi-projectivity of `U`. The
ground field is `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

namespace RDivisor

section Helpers

variable {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z}

private theorem isRelativelyAmple_add_aux {A A' : RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple g A)
    (hA' : MMP.Flips.IsRelativelyAmple g A') : MMP.Flips.IsRelativelyAmple g (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

private theorem isRelativelyAmple_smul_aux {A : RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple g A) {c : ℝ} (hc : 0 < c) :
    MMP.Flips.IsRelativelyAmple g (c • A) := by
  obtain ⟨m, r, L', hm, hr, hL', rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L', hm, fun j => mul_pos hc (hr j), hL', by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

end Helpers

/-- Let `π : X ⟶ U` be a morphism of normal complex varieties with `U` quasi-projective, `D₀` an
`ℝ`-divisor on `X` and `D i` finitely many `ℝ`-Cartier divisors on `X`. Then the set of
`t : ι → ℝ` such that `D₀ + ∑ i, t i • D i` is pseudo-effective over `U` is closed. -/
@[mmp "lem_bcv_model_pseff_closed"]
public theorem isClosed_setOf_isPseudoEffectiveOver_add_sum_smul {X U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX)
    (hU : IsNormalVariety ℂ sU) (hUq : IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U}
    (hπ : π ≫ sU = sX) {ι : Type*} [Fintype ι] (D₀ : RDivisor X) (D : ι → RDivisor X)
    (hD : ∀ i, Flips.IsCartierCombination (D i)) :
    IsClosed {t : ι → ℝ | (D₀ + ∑ i, t i • D i).IsPseudoEffectiveOver π} := by
  refine isClosed_of_closure_subset fun t ht => ?_
  rw [mem_closure_iff] at ht
  obtain ⟨s0, -, hs0⟩ := ht Set.univ isOpen_univ trivial
  have hs0' : (D₀ + ∑ i, s0 i • D i).IsPseudoEffectiveOver π := hs0
  have hproj := hs0'.1
  haveI : IsProper π := hproj.isProper
  haveI : IsDominant π := hs0'.isDominant
  haveI : IsIntegral X := hX.1.toIsIntegral
  show (D₀ + ∑ i, t i • D i).IsPseudoEffectiveOver π
  refine ⟨hproj, fun A hA ε hε => ?_⟩
  have hA2 : MMP.Flips.IsRelativelyAmple π ((ε / 2) • A) :=
    isRelativelyAmple_smul_aux hA (by positivity)
  obtain ⟨δ, hδ, hpert⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU
    hX hU π hπ hA2 D hD
  obtain ⟨s, hsU, hs⟩ := ht {s | ∀ i, |s i - t i| < δ}
    (by
      have : {s : ι → ℝ | ∀ i, |s i - t i| < δ} = ⋂ i, (fun s : ι → ℝ => |s i - t i|) ⁻¹'
          Set.Iio δ := by ext s; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Iio.preimage ((continuous_apply i).sub continuous_const).abs)
    (fun i => by simpa [hδ] using hδ)
  have hs' : (D₀ + ∑ i, s i • D i).IsPseudoEffectiveOver π := hs
  have hbig : (D₀ + ∑ i, s i • D i + (ε / 2) • A).IsBigOver π := by
    simpa using hs'.2 A hA (ε / 2) (by positivity)
  obtain ⟨A'', -, hA''amp, B'', hB'', hlin⟩ :=
    IsBigOver.exists_isRelativelyAmple_add_nonneg hX.1 hUq hπ hbig
  have hA' : MMP.Flips.IsRelativelyAmple π
      ((ε / 2) • A + ∑ i, (t i - s i) • D i) :=
    hpert (fun i => t i - s i) (fun i => by rw [abs_sub_comm]; exact hsU i)
  have hamp : MMP.Flips.IsRelativelyAmple π
      (QDivisor.toRDivisor A'' + ((ε / 2) • A + ∑ i, (t i - s i) • D i)) :=
    isRelativelyAmple_add_aux hA''amp hA'
  have heq : D₀ + ∑ i, t i • D i + ε • A =
      (D₀ + ∑ i, s i • D i + (ε / 2) • A) + ((ε / 2) • A + ∑ i, (t i - s i) • D i) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    have : ε • A = (ε / 2) • A + (ε / 2) • A := by rw [← add_smul]; congr 1; ring
    rw [this]
    abel
  have hbig2 : (D₀ + ∑ i, t i • D i + ε • A).IsBigOver π := by
    refine isBigOver_of_rLinearlyEquivalentOver_add (A := QDivisor.toRDivisor A'' +
      ((ε / 2) • A + ∑ i, (t i - s i) • D i)) (B := B'') hUq.toIsVariety π hproj hamp hB'' ?_
    obtain ⟨k, l, r, φ, s', L, hL, h⟩ := hlin
    refine ⟨k, l, r, φ, s', L, hL, ?_⟩
    rw [heq, ← h]
    abel
  exact hbig2

end RDivisor

end MMP.Mori
