module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderLimit
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Approximating an effective divisor bounded by `σ_Γ(D)`

Let `X` be a smooth projective variety over `ℂ`, `D` an `ℝ`-divisor on `X`, `F ≥ 0` an
`ℝ`-divisor with `coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ` of `X`, `H` an ample divisor
and `ε' > 0`, `θ > 0` reals. Then there are `ε ∈ (0, ε'/2)` and an `ℝ`-divisor `F'` with
`0 ≤ F' ≤ F`, such that `coeff_Γ(F') ≤ o_Γ(D + ε H)` for every prime divisor `Γ`, every
coefficient of `F - F'` is less than `θ`, and `(D - F + ε' H) - (D + ε H - F')` is ample.

Write `F = ∑ fᵢ Γᵢ` with distinct prime divisors `Γᵢ`. Since ampleness is open, there is
`η ∈ (0, θ]` such that `(ε'/2) H - ∑ uᵢ Γᵢ` is ample whenever `0 ≤ uᵢ < η` for all `i`. Since
`o_{Γᵢ}(D + ε H) → σ_{Γᵢ}(D) ≥ fᵢ` as `ε → 0⁺` (`DivisorOver.tendsto_asymptoticOrder_add_smul`), a
small `ε` makes `min(fᵢ, o_{Γᵢ}(D + ε H)) > fᵢ - η`. Take `F' = ∑ min(fᵢ, o_{Γᵢ}(D + ε H)) Γᵢ`;
then `(D - F + ε' H) - (D + ε H - F')` is the sum of the ample divisors `(ε'/2) H - (F - F')` and
`(ε'/2 - ε) H`.

## Main results

* `exists_approximation_of_coeff_le_sigma`: for effective `F` with `coeff_Γ(F) ≤ σ_Γ(D)`, there are
  `ε ∈ (0, ε'/2)` and `0 ≤ F' ≤ F` with `coeff_Γ(F') ≤ o_Γ(D + ε H)`, every coefficient of `F - F'`
  less than `θ`, and `(D - F + ε' H) - (D + ε H - F')` ample.

## Implementation notes

The variety `X` is given by its structure morphism `sX : X ⟶ Spec ℂ`: smoothness is the instance
`IsSmoothVariety ℂ sX` and projectivity is the hypothesis `IsGrothendieckProjective sX`.

In [Nakayama2004, III.1] the divisor `D` is pseudo-effective.
`exists_approximation_of_coeff_le_sigma` does not assume this: if `σ_{Γᵢ}(D) = +∞` then
`o_{Γᵢ}(D + ε H) → +∞` as `ε → 0⁺`, so `min(fᵢ, o_{Γᵢ}(D + ε H)) = fᵢ` for small `ε`.

In [Nakayama2004, III.1] `H` is an ample Cartier divisor; `exists_approximation_of_coeff_le_sigma`
allows any `ℝ`-divisor `H` that is ample relative to `sX` (`Flips.IsRelativelyAmple`), which
includes every ample Cartier divisor.

The orders `σ_Γ` and `o_Γ` take values in `ℝ≥0∞`, so coefficients enter through `ENNReal.ofReal`;
the coefficients of `F` and `F'` are nonnegative. For a prime divisor `Γ`, `σ_Γ` and `o_Γ` are
taken along `DivisorOver.ofPrimeDivisor ℂ hX Γ`, where `hX : IsNormalVariety ℂ sX` is the normal
variety structure on `X`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry Filter Topology

namespace MMP.Mori.RDivisor

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety'' {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- Let `X` be a smooth projective variety over `ℂ`, `D` an `ℝ`-divisor, `F ≥ 0` an `ℝ`-divisor
with `coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ`, `H` an ample `ℝ`-divisor on `X`, and
`ε' > 0`, `θ > 0`. Then there are `ε ∈ (0, ε'/2)` and `F'` with `0 ≤ F' ≤ F`,
`coeff_Γ(F') ≤ o_Γ(D + ε H)` for every prime divisor `Γ`, every coefficient of `F - F'` less than
`θ`, and `(D - F + ε' H) - (D + ε H - F')` ample. -/
@[mmp "lem_nak_sigma_subtract_approximation"]
public theorem exists_approximation_of_coeff_le_sigma {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (hX : IsNormalVariety ℂ sX) (hP : IsGrothendieckProjective sX)
    {D F H : RDivisor X} (hF₀ : 0 ≤ F)
    (hF : ∀ Γ : PrimeDivisor X,
      ENNReal.ofReal (F.coeff Γ) ≤ (DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D)
    (hH : Flips.IsRelativelyAmple sX H) {ε' θ : ℝ} (hε' : 0 < ε') (hθ : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε' / 2 ∧ ∃ F' : RDivisor X, 0 ≤ F' ∧ F' ≤ F ∧
      (∀ Γ : PrimeDivisor X, ENNReal.ofReal (F'.coeff Γ) ≤
        (DivisorOver.ofPrimeDivisor ℂ hX Γ).asymptoticOrder (D + ε • H)) ∧
      (∀ Γ : PrimeDivisor X, (F - F').coeff Γ < θ) ∧
      Flips.IsRelativelyAmple sX ((D - F + ε' • H) - (D + ε • H - F')) := by
  classical
  haveI : IsProper sX := hP.isProper
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI hBv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed _
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hBn : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := ⟨hBv, inferInstance⟩
  have hCC := isCartierCombination_of_isSmoothVariety'' sX
  have hF0 : ∀ Γ, 0 ≤ F Γ := fun Γ => by simpa using hF₀ Γ
  set S : Finset (PrimeDivisor X) := F.support with hS
  obtain ⟨δ, hδ, hδamp⟩ := Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
    (𝟙 (Spec (.of ℂ))) hXn hBn sX (Category.comp_id _) (hH.smul (half_pos hε'))
    (ι := S) (fun i => -(Finsupp.single (i : PrimeDivisor X) (1 : ℝ))) (fun i => hCC _)
  set η : ℝ := min δ θ with hη
  have hηpos : 0 < η := lt_min hδ hθ
  have hlim : ∀ Γ ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (F Γ - η / 2) <
      (DivisorOver.ofPrimeDivisor ℂ hX Γ).asymptoticOrder (D + ε • H) := by
    intro Γ hΓ
    have hpos : 0 < F Γ := lt_of_le_of_ne (hF0 Γ) (Finsupp.mem_support_iff.1 hΓ).symm
    have h1 : ENNReal.ofReal (F Γ - η / 2) < (DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)) (hF Γ)
    exact (DivisorOver.tendsto_asymptoticOrder_add_smul hP
      (DivisorOver.ofPrimeDivisor ℂ hX Γ) D hH).eventually_const_lt h1
  have hall := (Filter.eventually_all_finset S).2 hlim
  obtain ⟨ε, hεS, hεpos, hεlt⟩ := (hall.and (Ioo_mem_nhdsGT (half_pos hε'))).exists
  let m : PrimeDivisor X → ENNReal := fun Γ => min (ENNReal.ofReal (F Γ))
    ((DivisorOver.ofPrimeDivisor ℂ hX Γ).asymptoticOrder (D + ε • H))
  have hm_le : ∀ Γ, m Γ ≤ ENNReal.ofReal (F Γ) := fun Γ => min_le_left _ _
  have hm_ne : ∀ Γ, m Γ ≠ ⊤ := fun Γ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm_le Γ)
  let F' : RDivisor X := Finsupp.onFinset S (fun Γ => (m Γ).toReal) (by
    intro Γ hΓ
    by_contra h
    apply hΓ
    have h0 : F Γ = 0 := by simpa [hS] using h
    have : m Γ = 0 := le_antisymm (by simpa [h0] using hm_le Γ) zero_le
    simp [this])
  have hF'apply : ∀ Γ, F' Γ = (m Γ).toReal := fun Γ => by simp [F']
  have hF'0 : ∀ Γ, 0 ≤ F' Γ := fun Γ => by rw [hF'apply]; exact ENNReal.toReal_nonneg
  have hF'le : ∀ Γ, F' Γ ≤ F Γ := fun Γ => by
    rw [hF'apply]
    calc (m Γ).toReal ≤ (ENNReal.ofReal (F Γ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm_le Γ)
      _ = F Γ := ENNReal.toReal_ofReal (hF0 Γ)
  have hdiff : ∀ Γ, 0 ≤ F Γ - F' Γ ∧ F Γ - F' Γ < η := by
    intro Γ
    refine ⟨sub_nonneg.2 (hF'le Γ), ?_⟩
    by_cases hΓ : Γ ∈ S
    · have hpos : 0 < F Γ := lt_of_le_of_ne (hF0 Γ) (Finsupp.mem_support_iff.1 hΓ).symm
      have h1 : ENNReal.ofReal (F Γ - η / 2) < m Γ :=
        lt_min ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)) (hεS Γ hΓ)
      rw [hF'apply]
      by_cases hx : 0 ≤ F Γ - η / 2
      · have := (ENNReal.ofReal_lt_iff_lt_toReal hx (hm_ne Γ)).1 h1
        linarith
      · have := ENNReal.toReal_nonneg (a := m Γ)
        linarith
    · have h0 : F Γ = 0 := by simpa [hS] using hΓ
      have := hF'le Γ
      have := hF'0 Γ
      linarith
  have hsum : ∑ i : S, (F i - F' i) • (-(Finsupp.single (i : PrimeDivisor X) (1 : ℝ))) =
      -(F - F') := by
    rw [Finset.sum_coe_sort S (fun i => (F i - F' i) • (-(Finsupp.single i (1 : ℝ))))]
    refine Finsupp.ext fun Γ => ?_
    by_cases hΓ : Γ ∈ S
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hΓ]
    · have h0 : F Γ = 0 := by simpa [hS] using hΓ
      have h1 := hF'le Γ
      have h2 := hF'0 Γ
      have : F' Γ = 0 := by linarith
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hΓ, h0, this]
  have hamp := hδamp (fun i => F i - F' i) (fun i => by
    rw [abs_of_nonneg (hdiff i).1]
    exact lt_of_lt_of_le (hdiff i).2 (min_le_left _ _))
  rw [hsum] at hamp
  refine ⟨ε, hεpos, hεlt, F', fun Γ => by simpa using hF'0 Γ, hF'le, ?_, ?_, ?_⟩
  · intro Γ
    calc ENNReal.ofReal (F'.coeff Γ) = m Γ := by
          rw [DivisorWithCoeffs.coeff_apply, hF'apply, ENNReal.ofReal_toReal (hm_ne Γ)]
      _ ≤ _ := min_le_right _ _
  · intro Γ
    exact lt_of_lt_of_le (hdiff Γ).2 (min_le_right _ _)
  · have heq : (D - F + ε' • H) - (D + ε • H - F') =
        ((ε' / 2) • H + -(F - F')) + (ε' / 2 - ε) • H := by module
    rw [heq]
    exact hamp.add (hH.smul (sub_pos.2 hεlt))

end MMP.Mori.RDivisor
