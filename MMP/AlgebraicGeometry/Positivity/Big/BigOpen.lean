module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Bigness is an open condition

Let `X` be a smooth projective variety over `ℂ`, `D` a big `ℝ`-divisor and `B₁, …, Bₖ`
`ℝ`-divisors on `X`. Then there is `δ > 0` such that `D + ∑ tᵢ Bᵢ` is big whenever `|tᵢ| < δ`
for every `i`.

## Main results

* `Mori.RDivisor.IsBigOver.exists_pos_isBigOver_add_sum_smul`: small real perturbations of a
  big `ℝ`-divisor in finitely many fixed directions remain big.

## Implementation notes

Bigness is `Mori.RDivisor.IsBigOver` along the structure morphism `sX : X ⟶ Spec ℂ`, which already
contains projectivity of `sX`. The divisors `Bᵢ` are indexed by an arbitrary finite type `ι` rather
than by `{1, …, k}`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a big
`ℝ`-divisor and `Bᵢ` (`i ∈ ι`, `ι` finite) `ℝ`-divisors on `X`. Then there is `δ > 0` such that
`D + ∑ᵢ tᵢ • Bᵢ` is big whenever `|tᵢ| < δ` for all `i`. -/
@[mmp "lem_nak_big_open"]
public theorem IsBigOver.exists_pos_isBigOver_add_sum_smul {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsBigOver sX) {ι : Type*} [Fintype ι]
    (B : ι → RDivisor X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ι → ℝ, (∀ i, |t i| < δ) → (D + ∑ i, t i • B i).IsBigOver sX := by
  classical
  have hX : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsProper sX := AlgebraicGeometry.IsProjective.isProper hD.1
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  haveI : IsIntegral (Spec (CommRingCat.of ℂ)) := inferInstance
  haveI : IsSeparated (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
  haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
  haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
  have hU : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  obtain ⟨m, hm, H, hH0, hHamp, E, hE, hQ⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hA : MMP.Flips.IsRelativelyAmple sX ((m : ℝ)⁻¹ • Divisor.toRDivisor H) :=
    ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => H, le_rfl,
      fun _ => inv_pos.2 (by exact_mod_cast hm), fun _ => hHamp, by simp⟩
  obtain ⟨δ, hδ, hpert⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
    (𝟙 (Spec (.of ℂ))) ⟨hX, inferInstance⟩ ⟨hU, inferInstance⟩ sX
    (Category.comp_id _) hA B
    (fun i => Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart _)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hD.1 (hpert t ht) hE ?_
  obtain ⟨k, q, φ, hq⟩ := hQ
  refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
  rw [← hq]
  abel

end MMP.Mori.RDivisor
