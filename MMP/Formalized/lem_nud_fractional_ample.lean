module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Absorbing fractional parts into a multiple of an ample divisor

Let `X` be a smooth projective variety over a field `k`, `H` an ample Cartier divisor and
`D₁, …, D_l` prime divisors on `X`. Then there is an integer `c ≥ 1` such that
`c H - ∑ⱼ fⱼ Dⱼ` is ample for all real `f₁, …, f_l ∈ [0, 1]`.

On a smooth variety every Weil divisor is Cartier, so the `Dⱼ` are Cartier; ampleness of
`ℝ`-Cartier divisors is open in finitely many Cartier directions, giving `δ > 0` with
`H + ∑ⱼ tⱼ Dⱼ` ample whenever all `|tⱼ| < δ`. For an integer `c > 1/δ` and `fⱼ ∈ [0, 1]`,
`H - ∑ⱼ (fⱼ / c) Dⱼ` is ample, hence so is `c` times it.

## Main results

* `Mori.RDivisor.exists_isRelativelyAmple_nsmul_sub_sum_single`: one integer `c ≥ 1` makes
  `c H - ∑ⱼ fⱼ Dⱼ` ample for every `f ∈ [0, 1]^l`.

## Implementation notes

In [BCHM] the base field is `ℂ`; here `k` is an arbitrary field. Smoothness of `X` is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec k`. Projectivity is
replaced by properness of `sX`: a proper `X` carrying an ample `H` is projective. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from smoothness; they are assumed
because the divisor predicates are stated under them. Ampleness of `H` is
`Flips.IsRelativelyAmpleCartier` along `sX`, which includes that `H` is Cartier, and ampleness of
the `ℝ`-divisor is `Flips.IsRelativelyAmple` along `sX`. The prime divisors are a family
`D : ι → PrimeDivisor X` over a finite type, and `∑ⱼ fⱼ Dⱼ` is `∑ j, Finsupp.single (D j) (f j)`;
the `Dⱼ` need not be distinct.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety_aux {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1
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

/-- **Absorbing fractional parts into a multiple of an ample divisor.** Let `X` be a smooth
proper variety over a field `k` with structure morphism `sX`, `H` an ample Cartier divisor and
`D j` finitely many prime divisors on `X`. Then there is an integer `c ≥ 1` such that
`c H - ∑ⱼ fⱼ Dⱼ` is ample for every family of reals `fⱼ ∈ [0, 1]`. -/
@[mmp "lem_nud_fractional_ample"]
public theorem exists_isRelativelyAmple_nsmul_sub_sum_single {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsProper sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {H : Divisor X}
    (hH : Flips.IsRelativelyAmpleCartier sX H) {ι : Type*} [Fintype ι]
    (D : ι → PrimeDivisor X) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ f : ι → ℝ, (∀ j, f j ∈ Set.Icc (0 : ℝ) 1) →
      Flips.IsRelativelyAmple sX
        ((c : ℝ) • Divisor.toRDivisor H - ∑ j, Finsupp.single (D j) (f j)) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety k sX := inferInstance
  haveI hBv : AlgebraicGeometry.IsVariety k (𝟙 (Spec (.of k))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed _
  have hfs : sX ≫ 𝟙 (Spec (.of k)) = sX := Category.comp_id _
  have hXn : MMP.Mori.IsNormalVariety k sX := ⟨hXv, inferInstance⟩
  have hBn : MMP.Mori.IsNormalVariety k (𝟙 (Spec (.of k))) := ⟨hBv, inferInstance⟩
  have hA : Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  obtain ⟨δ, hδ, hδamp⟩ := Flips.exists_pos_isRelativelyAmple_add_sum_smul k sX
    (𝟙 (Spec (.of k))) hXn hBn sX hfs hA
    (ι := ι) (fun i => (Finsupp.single (D i) (1 : ℝ)))
    (fun i => isCartierCombination_of_isSmoothVariety_aux sX _)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  refine ⟨n, ?_, fun f hf => ?_⟩
  · exact_mod_cast hn0
  · have h := hδamp (fun j => -(f j / n)) (fun j => by
      rw [abs_neg, abs_of_nonneg (div_nonneg (hf j).1 hn0.le)]
      calc f j / n ≤ 1 / n := div_le_div_of_nonneg_right (hf j).2 hn0.le
        _ < δ := hnδ)
    have h2 := h.smul hn0
    convert h2 using 1
    rw [smul_add, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    have : (n : ℝ) * -(f j / n) = -f j := by field_simp
    rw [this, neg_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end MMP.Mori.RDivisor
