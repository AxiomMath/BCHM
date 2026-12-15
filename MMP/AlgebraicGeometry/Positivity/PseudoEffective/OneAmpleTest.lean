module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Pseudo-effectivity is tested on one ample divisor

Let `X` be a normal projective variety over a field `k`, `H` an ample `ℝ`-divisor and `D` an
`ℝ`-divisor on `X` such that `D + ε H` is big for every real `ε > 0`. Then `D` is
pseudo-effective: for any ample `A` and `ε > 0`, openness of ampleness gives `δ > 0` with
`ε A - δ H` ample, and `D + ε A = (D + δ H) + (ε A - δ H)` is big plus ample, hence big.

## Main results

* `RDivisor.isPseudoEffectiveOver_of_forall_isBigOver_add_smul`: if `D + ε • H` is big for one
  ample `H` and all `ε > 0`, then `D` is pseudo-effective.

## Implementation notes

[BCHM] works on a smooth projective variety over `ℂ`; the argument only uses that `X` is a normal
projective variety, and works over an arbitrary field `k`, so the statement is made in that
generality (a smooth variety is normal). The variety `X` is an integral, locally Noetherian,
quasi-compact normal scheme with structure morphism `sX : X ⟶ Spec k`. Ampleness of `H` is
`Flips.IsRelativelyAmple` for `sX`. Projectivity of `sX` is not a separate hypothesis: it is
part of the bigness of `D + 1 • H`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Pseudo-effectivity is tested on one ample divisor.** Let `X` be a normal projective variety
over a field `k` with structure morphism `sX`, `H` an ample `ℝ`-divisor and `D` an `ℝ`-divisor on
`X` such that `D + ε • H` is big for every real `ε > 0`. Then `D` is pseudo-effective. -/
@[mmp "lem_nak_pseff_one_ample"]
public theorem isPseudoEffectiveOver_of_forall_isBigOver_add_smul {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {H D : RDivisor X} (hH : Flips.IsRelativelyAmple sX H)
    (hD : ∀ ε : ℝ, 0 < ε → (D + ε • H).IsBigOver sX) :
    D.IsPseudoEffectiveOver sX := by
  have hP : IsGrothendieckProjective sX := (hD 1 one_pos).1
  refine ⟨hP, fun A hA ε hε => ?_⟩
  haveI : IsProper sX := IsProjective.isProper hP
  have hXv : MMP.Mori.IsNormalVariety k sX :=
    ⟨(MMP.Mori.isVariety_iff k sX).mpr ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩
  have hHc : MMP.Flips.IsCartierCombination H := by
    obtain ⟨m, r, L, -, -, hL, rfl⟩ := hH
    exact ⟨m, r, L, fun j => (hL j).1, rfl⟩
  have hεA : MMP.Flips.IsRelativelyAmple sX (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    refine ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL, ?_⟩
    simp [Finset.smul_sum, mul_smul]
  haveI : IsNormal (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed k
  have hZv : MMP.Mori.IsNormalVariety k (𝟙 (Spec (CommRingCat.of k))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  obtain ⟨δ, hδ, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul k sX
    (𝟙 (Spec (CommRingCat.of k))) hXv hZv sX (Category.comp_id _) hεA
    (ι := Unit) (fun _ => H) (fun _ => hHc)
  have h1 := hamp (fun _ => -(δ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have h2 := (hD (δ / 2) (by positivity)).add_of_isPseudoEffectiveOver
    (isBigOver_of_isRelativelyAmple sX hP h1).isPseudoEffectiveOver
  convert h2 using 1
  rw [neg_smul]
  module

end MMP.Mori.RDivisor
