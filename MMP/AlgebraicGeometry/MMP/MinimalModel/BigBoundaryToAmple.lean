module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleKlt
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.Singularities.KltAmpleAbsorption
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution

/-!
# From a big boundary to an ample boundary

Let `π : X ⟶ U` be a morphism of normal projective complex varieties and `(X, Δ = A + B)` a log
canonical pair with `A ≥ 0` big over `U` and `B ≥ 0`, such that the augmented base locus
`𝐁₊(A/U)` contains no non-klt centre of `(X, Δ)`. If moreover some pair `(X, Δ₀)` is Kawamata log
terminal, then there is a klt pair `(X, Δ' = A' + B')` with `A'` an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor, `B' ≥ 0`, and `K_X + Δ' ∼_{ℝ,U} K_X + Δ`.

## Main results

* `IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver`: a log canonical
  pair `(X, A + B)` with `A` big over `U`, whose non-klt centres avoid `𝐁₊(A/U)`, on a variety
  carrying a klt pair, is `ℝ`-linearly equivalent over `U` to a klt pair `(X, A' + B')` with `A'`
  an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`; `X` and `U` are normal projective varieties and `π`
is a morphism over `ℂ`. The pairs `(X, A + B)`, `(X, Δ₀)` and `(X, Δ')` share the canonical
divisor `K` of dimension `n`; since a klt pair is in particular a log pair, the conclusion that
`(X, Δ')` is a klt log pair is `IsKawamataLogTerminal`. The `π`-ampleness of the `ℚ`-divisor
`A'` is `IsRelativelyAmple` of `QDivisor.toRDivisor A'`. A non-klt centre is a closed subset of
`X`, and "`𝐁₊(A/U)` contains no non-klt centre" says that no `Z` with
`IsNonKltCentre sX (A + B) Z` is a subset of `𝐁₊(A/U)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.7.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.BCHM

section Aux

private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

open Classical in
private theorem coeff_sum_single_aux {Y : Scheme.{0}} (S : Finset (Mori.PrimeDivisor Y))
    (F : Mori.PrimeDivisor Y) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y) F =
      if F ∈ S then 1 else 0 := by
  change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) F = _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Every finite set of prime divisors of a normal variety over `ℂ` consists of components of
the reduced divisor `G` of a triple. -/
private theorem exists_triple {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : Mori.IsNormalVariety ℂ sX) [IsLocallyNoetherian X] [IsNormal X]
    (F : Finset (Mori.PrimeDivisor X)) :
    ∃ T : LogResolutionTriple sX, ∀ P ∈ F, T.G.coeff P ≠ 0 := by
  classical
  set G : Divisor X := ∑ E ∈ F, Finsupp.single E (1 : ℤ) with hG
  have hG01 : MMP.Intersection.IsReducedEffective G := fun P => by
    rw [hG, coeff_sum_single_aux]
    split_ifs <;> simp
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun E => by
    have h := hG01 E
    rw [Divisor.coeff_toRDivisor]
    rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨Y, f, hlr, -⟩ := MMP.Flips.exists_isLogResolution_isProjectiveMorphism sX hX
    (Divisor.toRDivisor G) hbd
  have hlr' := hlr
  obtain ⟨-, -, -, -, hf, G', -, hiff, hsnc⟩ := hlr
  refine ⟨⟨Y, f, G', G, hG01, hlr', hsnc, fun P hP => (hiff P).2 (Or.inr hP), ?_⟩, ?_⟩
  · intro hf' P hP
    refine (hiff P).2 (Or.inl ?_)
    change (RationalMap.transformDivisor _ (Divisor.toRDivisor G)).coeff P ≠ 0
    rw [transformDivisor_toRDivisor_aux, Divisor.coeff_toRDivisor]
    exact_mod_cast hP
  · intro P hP
    show G.coeff P ≠ 0
    rw [hG, coeff_sum_single_aux, if_pos hP]
    exact one_ne_zero

end Aux

section Ample

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem toRDivisor_apply (D : QDivisor X) (P : Mori.PrimeDivisor X) :
    (QDivisor.toRDivisor D) P = ((D P : ℚ) : ℝ) := rfl

private theorem toRDivisor_smul_toQDivisor (c : ℚ) (H : Divisor X) :
    QDivisor.toRDivisor (c • Divisor.toQDivisor H) = (c : ℝ) • Divisor.toRDivisor H := by
  ext P
  change (((c • Divisor.toQDivisor H).coeff P : ℚ) : ℝ) = (c : ℝ) * ((H.coeff P : ℤ) : ℝ)
  rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
  push_cast
  ring

private theorem nonneg_smul_toQDivisor {c : ℚ} (hc : 0 ≤ c) {H : Divisor X}
    (hH : H.IsEffective) : 0 ≤ c • Divisor.toQDivisor H := by
  have := DivisorWithCoeffs.isEffective_iff_nonneg.1 hH
  intro P
  have h1 : (0 : ℤ) ≤ H P := this P
  change (0 : ℚ) ≤ c * ((H P : ℤ) : ℚ)
  have : (0 : ℚ) ≤ ((H P : ℤ) : ℚ) := by exact_mod_cast h1
  positivity

private theorem isRelativelyAmple_smul_toQDivisor {π : X ⟶ U} {c : ℚ} (hc : 0 < c)
    {H : Divisor X} (h : IsRelativelyAmpleCartier π H) :
    IsRelativelyAmple π (QDivisor.toRDivisor (c • Divisor.toQDivisor H)) := by
  refine ⟨1, fun _ => (c : ℝ), fun _ => H, le_rfl, fun _ => Rat.cast_pos.2 hc,
    fun _ => h, ?_⟩
  rw [toRDivisor_smul_toQDivisor]
  simp

private theorem isQCartier_smul_toQDivisor {c : ℚ} {H : Divisor X} (h : H.IsCartier) :
    (c • Divisor.toQDivisor H).IsQCartier :=
  MMP.Flips.QDivisor.IsQCartier.qsmul (QDivisor.isQCartier_toQDivisor h) c

end Ample

/-- **From a big to an ample boundary** (BCHM, Lemma 3.7.5). Let `π : X ⟶ U` be a morphism over
`ℂ` of normal projective complex varieties, `K` a canonical divisor of `X` of dimension `n`, and
`(X, A + B)` a log canonical pair with `A ≥ 0` big over `U` and `B ≥ 0`, such that no non-klt
centre of `(X, A + B)` is contained in `𝐁₊(A/U)`. If `(X, Δ₀)` is klt, then there are an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor `A'` and an `ℝ`-divisor `B' ≥ 0` such that
`(X, A' + B')` is klt and `K + A' + B' ∼_{ℝ,U} K + A + B`. -/
@[mmp "lem_bcv_big_to_ample"]
public theorem IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {A B Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K (A + B)) (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B)
    (hZ : ∀ Z : Set X, IsNonKltCentre sX (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (A' : QDivisor X) (B' : RDivisor X), A'.IsEffective ∧ A'.IsQCartier ∧
      IsRelativelyAmple π (QDivisor.toRDivisor A') ∧ 0 ≤ B' ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor A' + B') ∧
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')).RLinearlyEquivalentOver π
        (Divisor.toRDivisor K + (A + B)) := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hX.isProjective
  haveI : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  let V : AffineSubspace ℝ (RDivisor X) := AffineSubspace.mk' B ⊥
  haveI : FiniteDimensional ℝ V.direction := by
    rw [AffineSubspace.direction_mk']; infer_instance
  have hΔmem : (A + B) ∈ logCanonicalBoundaries sX n K A (V : Set (RDivisor X)) := by
    refine ⟨Set.mem_vadd_set.2 ⟨B, ⟨?_, ?_⟩, ?_⟩, ?_, hΔ⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 hB
    · rw [vadd_eq_add]
    · exact ⟨hΔ.1.isNormalVariety, fun E => (hΔ.1.isBoundary E).1, n, K, hΔ.2.1, hΔ.2.2.1⟩
  have hhull : ∀ Θ ∈ convexHull ℝ (Set.range fun _ : Unit => A + B), Θ = A + B := by
    intro Θ hΘ
    rw [Set.range_const, convexHull_singleton] at hΘ
    exact hΘ
  obtain ⟨A'', V', T, hgen, -, hT, -, hmain⟩ :=
    exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries hX hU hπ V hA hAbig
      (ι := Unit) (fun _ => A + B) (fun _ => hΔmem)
      (fun Θ hΘ Z hZ' => by rw [hhull Θ hΘ] at hZ'; exact hZ Z hZ')
      (J := Empty) (fun e => e.elim)
  obtain ⟨⟨hmem, -, hlcΘ⟩, -⟩ := hmain (A + B)
    (subset_convexHull ℝ _ (Set.mem_range_self ()))
  obtain ⟨B'', ⟨-, hB''e⟩, hB''eq⟩ := Set.mem_vadd_set.1 hmem
  have hB''0 : 0 ≤ B'' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hB''e
  have hΘeq : QDivisor.toRDivisor A'' + B'' = A + B + T := by
    simpa only [vadd_eq_add] using hB''eq
  obtain ⟨n₁, H₁, h2₁, heff₁, hamp₁, hAH₁, -⟩ := hgen
  have hA''form : A'' = ((n₁ () : ℚ)⁻¹) • Divisor.toQDivisor (H₁ ()) := hAH₁ ()
  have hn₁ : (0 : ℚ) < ((n₁ () : ℚ)⁻¹) := by
    have := h2₁ ()
    positivity
  have hA''0 : 0 ≤ QDivisor.toRDivisor A'' := by
    intro P
    have := nonneg_smul_toQDivisor hn₁.le (heff₁ ())
    rw [← hA''form] at this
    change (0 : ℝ) ≤ ((A'' P : ℚ) : ℝ)
    exact_mod_cast this P
  have hA''amp : IsRelativelyAmple π (QDivisor.toRDivisor A'') := by
    rw [hA''form]
    exact isRelativelyAmple_smul_toQDivisor hn₁ (hamp₁ ())
  have hlc'' : IsLogCanonical sX n K (QDivisor.toRDivisor A'' + B'') := by
    rw [hΘeq]; exact hlcΘ
  obtain ⟨B₁, hB₁e, -, -, hB₁klt, hM⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_isRelativelyAmple_sub hUn π hπ hlc'' hA''amp
      hA''0 hB''0 hΔ₀
  obtain ⟨m, a, Ml, hm, ha, hMl, hMeq⟩ := hM
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ l, a l)
  have hsum0 : 0 ≤ ∑ l, a l := Finset.sum_nonneg fun l _ => (ha l).le
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt hsum0 hN
  have haN : ∀ l, a l ≤ N := fun l =>
    (Finset.single_le_sum (fun l _ => (ha l).le) (Finset.mem_univ l)).trans hN.le
  have hNpos' : 0 < N := by exact_mod_cast hNpos
  let s : Fin m → ℝ := fun l => a l / N
  have hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
    ⟨div_nonneg (ha l).le hNpos.le, (div_le_one hNpos).2 (haN l)⟩
  obtain ⟨T0, hT0⟩ := exists_triple hXn (QDivisor.toRDivisor B₁).support
  obtain ⟨Af, hfam, hAf⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver (J := Unit)
    hX hU hπ (fun _ => T0) (ι := Fin m) (fun l => (N : ℚ) • Divisor.toQDivisor (Ml l))
    (fun l => isQCartier_smul_toQDivisor (hMl l).1)
    (fun l => isRelativelyAmple_smul_toQDivisor (by exact_mod_cast hNpos') (hMl l))
  have hklt := IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily hB₁klt (π := π)
    (T := fun _ : Unit => T0) () (fun P hP => Finsupp.mem_support_iff.2 (hT0 P hP)) hfam hs
  obtain ⟨nn, H, h2, heff, hamp, hAH, -⟩ := hfam
  let l₀ : Fin m := ⟨0, hm⟩
  have hs0 : 0 < s l₀ := div_pos (ha l₀) hNpos
  obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs0
  have hq0' : (0 : ℚ) < q := Rat.cast_pos.1 hq0
  have hnn : (0 : ℚ) < ((nn l₀ : ℚ)⁻¹) := by
    have := h2 l₀
    positivity
  have hAl₀ : q • Af l₀ = (q * ((nn l₀ : ℚ)⁻¹)) • Divisor.toQDivisor (H l₀) := by
    rw [hAH l₀, smul_smul]
  have hc : 0 < q * ((nn l₀ : ℚ)⁻¹) := mul_pos hq0' hnn
  have hAf0 : ∀ l P, (0 : ℚ) ≤ Af l P := fun l P => by
    have := nonneg_smul_toQDivisor (inv_nonneg.2 (Nat.cast_nonneg (nn l))) (heff l)
    rw [← hAH l] at this
    exact this P
  have hB₁0 : ∀ P, (0 : ℚ) ≤ B₁ P := fun P =>
    DivisorWithCoeffs.isEffective_iff_nonneg.1 hB₁e P
  refine ⟨q • Af l₀, QDivisor.toRDivisor B₁ + ∑ l, s l • QDivisor.toRDivisor (Af l) -
    QDivisor.toRDivisor (q • Af l₀), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAl₀]
    exact DivisorWithCoeffs.isEffective_iff_nonneg.2 (nonneg_smul_toQDivisor hc.le (heff l₀))
  · rw [hAl₀]
    exact isQCartier_smul_toQDivisor (hamp l₀).1
  · rw [hAl₀]
    exact isRelativelyAmple_smul_toQDivisor hc (hamp l₀)
  · intro P
    have e1 : (QDivisor.toRDivisor B₁ + ∑ l, s l • QDivisor.toRDivisor (Af l) -
        QDivisor.toRDivisor (q • Af l₀)) P =
        ((B₁ P : ℚ) : ℝ) + ∑ l, s l * ((Af l P : ℚ) : ℝ) - q * ((Af l₀ P : ℚ) : ℝ) := by
      simp [Finsupp.finset_sum_apply, toRDivisor_apply]
    have hsum : s l₀ * ((Af l₀ P : ℚ) : ℝ) ≤ ∑ l, s l * ((Af l P : ℚ) : ℝ) :=
      Finset.single_le_sum (f := fun l => s l * ((Af l P : ℚ) : ℝ))
        (fun l _ => mul_nonneg (hs l).1 (by exact_mod_cast hAf0 l P)) (Finset.mem_univ l₀)
    have h3 : (q : ℝ) * ((Af l₀ P : ℚ) : ℝ) ≤ s l₀ * ((Af l₀ P : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right hqs.le (by exact_mod_cast hAf0 l₀ P)
    have h4 : (0 : ℝ) ≤ ((B₁ P : ℚ) : ℝ) := by exact_mod_cast hB₁0 P
    exact le_of_le_of_eq (by linarith : (0 : ℝ) ≤ _) e1.symm
  · rw [add_sub_cancel]
    exact hklt
  · rw [RDivisor.rLinearlyEquivalentOver_iff_sub_mem, add_sub_add_left_eq_sub]
    have key : QDivisor.toRDivisor B₁ + ∑ j, a j • Divisor.toRDivisor (Ml j) = A + B + T := by
      rw [← hMeq, ← hΘeq]; abel
    have hS2 : ∑ l, s l • QDivisor.toRDivisor ((N : ℚ) • Divisor.toQDivisor (Ml l)) =
        ∑ j, a j • Divisor.toRDivisor (Ml j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [toRDivisor_smul_toQDivisor, smul_smul]
      congr 1
      simp only [s, Rat.cast_natCast]
      field_simp
    have hsum : ∑ l, s l • (QDivisor.toRDivisor (Af l) -
        QDivisor.toRDivisor ((N : ℚ) • Divisor.toQDivisor (Ml l))) =
        ∑ l, s l • QDivisor.toRDivisor (Af l) - ∑ j, a j • Divisor.toRDivisor (Ml j) := by
      rw [← hS2, ← Finset.sum_sub_distrib]
      simp only [smul_sub]
    have hmem : ∑ l, s l • (QDivisor.toRDivisor (Af l) -
        QDivisor.toRDivisor ((N : ℚ) • Divisor.toQDivisor (Ml l))) + T ∈
        RDivisor.rLinearlyTrivialOver π := by
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (hAf l).rLinearlyEquivalentOver) ?_
      simpa using RDivisor.rLinearlyEquivalentOver_iff_sub_mem.1 hT
    convert hmem using 1
    rw [hsum, ← sub_eq_zero]
    calc _ = (QDivisor.toRDivisor B₁ + ∑ j, a j • Divisor.toRDivisor (Ml j)) - (A + B + T) := by
          abel
      _ = 0 := by rw [key, sub_self]

end MMP.Flips
