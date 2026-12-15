module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
# Adding general ample divisors keeps a pair log canonical

Let `π : X ⟶ U` be a morphism from a normal variety `X`, `(X, Θ)` a log canonical pair and
`(f, Σ, G)` a log resolution triple on `X` (`BCHM.LogResolutionTriple`) with `Supp Θ ⊆ G`. If
`A_1, …, A_l` is a general family of ample `ℚ`-divisors over `U` with respect to `(f, Σ, G)`
(`BCHM.IsGeneralAmpleFamily`) and `0 ≤ s_i ≤ 1`, then `(X, Θ + ∑ s_i A_i)` is log canonical.
Writing `A_i = H_i / k_i` with `k_i ≥ 2`, the `H_i` are reduced, without common components with
each other or with `Θ`, so `Θ + ∑ s_i A_i` is a boundary; and `f` is a log resolution of
`(X, Θ + ∑ s_i A_i)` whose exceptional discrepancies are those of `(X, Θ)`.

## Main results

* `BCHM.IsGeneralAmpleFamily.isLogCanonical_add_sum_smul`: `(X, Θ + ∑ s_i A_i)` is log canonical.

## Implementation notes

The general family may be taken with respect to a family `T` of log resolution triples; the
hypothesis `Supp Θ ⊆ G` is asked of one triple `T j`. The case of a single triple treated in [BCHM]
is the constant family. "`Supp Θ ⊆ G`" says that `G` has nonzero coefficient along every prime
divisor along which `Θ` does. That `π` is proper and `U` is a normal variety is not used, and is
not assumed. The base field is assumed perfect, as for the criterion of log canonicity on one log
resolution (`Flips.isLogCanonical_of_isLogResolution`); [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsGeneralAmpleFamily

open MMP.Mori MMP.Flips

/-- A reduced effective divisor with components among those of an snc divisor is snc. -/
private theorem isSNCDivisor_of_support_subset {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} {D D' : Divisor Y} (hD : IsSNCDivisor sY D)
    (hD' : ∀ P, D'.coeff P = 0 ∨ D'.coeff P = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sY D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hloc⟩ := hD.2.2 p hp
  refine ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz, fun a b hab => ?_, fun E => ?_⟩
  · exact Subtype.ext (Subtype.mk.inj (hj hab))
  · exact hloc ⟨E.1, h E.2.1, E.2.2⟩

section Strict

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]

/-- Every prime divisor `Q` of `X` has a strict transform `E` on `Y`. -/
private theorem exists_transformPrimeDivisor_inverse_eq (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    (Q : Mori.PrimeDivisor X) :
    ∃ E : Mori.PrimeDivisor Y,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some E := by
  obtain ⟨E, hE, -⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
    hX hY hf Q
  exact ⟨E, transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE⟩

/-- The coefficient of the pull-back of a Cartier divisor `H` along the strict transform `E` of
`Q` is the coefficient of `H` along `Q`. -/
private theorem coeff_eq_of_transformPrimeDivisor_inverse (hX : IsNormalVariety k sX)
    {f : Y ⟶ X} (hY : IsNormalVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some E)
    {H : Divisor X} (hc : H.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ H.supp}
    {H' : Divisor Y} (hp : H.IsPullback f hB H') : H'.coeff E = H.coeff Q := by
  obtain ⟨E₀, hE₀, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hY hf Q
  have hE₀' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE₀
  have : E = E₀ := Option.some.inj (h.symm.trans hE₀')
  subst this
  have h1 := MMP.Positivity.transformDivisor_of_isPullback_divisor hX hY hf hc hp
  have h2 := htr H'
  rw [h1] at h2
  exact h2.symm

/-- A prime divisor of `Y` which is not exceptional is the strict transform of a prime divisor
of `X`. -/
private theorem exists_strict_transform_eq [IsIntegral X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} (hn : topologicalKrullDim X = n) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    ∃ Q : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some P := by
  obtain ⟨Q, hQ, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hP
  exact ⟨Q, transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hQ⟩

/-- The coefficient of the strict transform `f⁻¹_* D` along the strict transform `E` of `Q` is the
coefficient of `D` along `Q`. -/
private theorem birationalInverseTransform_apply (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor Y}
    (h : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some E)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    birationalInverseTransform f hf D E = D Q := by
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h
    (fun Q' hQ' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
        (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h))) D

/-- A set of prime divisors on which a divisor `S` has nonzero coefficient is the set of
components of a reduced divisor supported in `S`. -/
private theorem exists_divisor_coeff_eq_one_iff (S : Divisor Y) (cond : Mori.PrimeDivisor Y → Prop)
    (h : ∀ P, cond P → S.coeff P ≠ 0) :
    ∃ G : Divisor Y, (∀ P, G.coeff P = 0 ∨ G.coeff P = 1) ∧ (∀ P, G.coeff P = 1 ↔ cond P) ∧
      G.support ⊆ S.support := by
  classical
  let G : Divisor Y := Finsupp.onFinset S.support (fun P => if cond P then 1 else 0)
    (fun P hP => by
      by_cases hc : cond P
      · refine Finsupp.mem_support_iff.2 ?_
        rw [← DivisorWithCoeffs.coeff_apply]
        exact h P hc
      · simp [hc] at hP)
  have hG : ∀ P, G.coeff P = if cond P then 1 else 0 := fun P => by
    rw [DivisorWithCoeffs.coeff_apply]
    simp [G, Finsupp.onFinset_apply]
  refine ⟨G, fun P => ?_, fun P => ?_, Finsupp.support_onFinset_subset⟩
  · rw [hG]
    split_ifs <;> simp
  · rw [hG]
    split_ifs with hc <;> simp [hc]

end Strict

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private theorem isCartierCombination_smul_toRDivisor {H : Divisor X} (hH : H.IsCartier) (c : ℝ) :
    IsCartierCombination (c • Divisor.toRDivisor H) :=
  ⟨1, fun _ => c, fun _ => H, fun _ => hH, by simp [toRDivisor_eq_mapCoeffs]⟩

private theorem isCartierCombination_sum_smul {ι : Type*} [Fintype ι] {nn : ι → ℕ}
    {H : ι → Divisor X} {A : ι → QDivisor X} (hH : ∀ i, (H i).IsCartier)
    (hAR : ∀ i, QDivisor.toRDivisor (A i) = ((nn i : ℝ)⁻¹) • Divisor.toRDivisor (H i))
    (s : ι → ℝ) : IsCartierCombination (∑ i, s i • QDivisor.toRDivisor (A i)) := by
  refine Finset.sum_induction _ IsCartierCombination (fun a b ha hb => ?_)
    MMP.Flips.IsCartierCombination.zero (fun i _ => ?_)
  · simpa using ha.smul_add_smul hb 1 1
  · rw [hAR i, smul_smul]
    exact isCartierCombination_smul_toRDivisor (hH i) _

end Cartier

section Coefficients

variable {X : Scheme.{u}}

private theorem coeff_toRDivisor_toQDivisor_smul {nn : ℕ} (H : Divisor X) (A : QDivisor X)
    (hA : A = ((nn : ℚ)⁻¹) • Divisor.toQDivisor H) :
    QDivisor.toRDivisor A = ((nn : ℝ)⁻¹) • Divisor.toRDivisor H := by
  ext P
  simp [QDivisor.coeff_toRDivisor, hA, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor,
    Divisor.coeff_toRDivisor]

private theorem nonneg_and_sum_smul_inv_mul_le_one {ι : Type*} [Fintype ι] {s : ι → ℝ} {nn : ι → ℕ}
    {c : ι → ℤ} (hn2 : ∀ i, 2 ≤ nn i) (hc : ∀ i, 0 ≤ c i) (hs₀ : ∀ i, 0 ≤ s i)
    (hs₁ : ∀ i, s i ≤ 1) (hsum : ∑ i, c i ≤ 1) :
    0 ≤ ∑ i, s i * ((nn i : ℝ)⁻¹ * (c i : ℝ)) ∧ ∑ i, s i * ((nn i : ℝ)⁻¹ * (c i : ℝ)) ≤ 1 := by
  have hnnr : ∀ i, (0 : ℝ) ≤ (c i : ℝ) := fun i => by exact_mod_cast hc i
  have hterm : ∀ i, s i * ((nn i : ℝ)⁻¹ * (c i : ℝ)) ≤ 1 / 2 * (c i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ nn i := by exact_mod_cast hn2 i
    have hinv : ((nn i : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    have hc' : 0 ≤ (nn i : ℝ)⁻¹ * (c i : ℝ) := mul_nonneg (inv_nonneg.2 (by positivity)) (hnnr i)
    calc s i * ((nn i : ℝ)⁻¹ * (c i : ℝ))
        ≤ 1 * ((nn i : ℝ)⁻¹ * (c i : ℝ)) := mul_le_mul_of_nonneg_right (hs₁ i) hc'
      _ ≤ 1 / 2 * (c i : ℝ) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hinv (hnnr i)
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hs₀ i)
    (mul_nonneg (inv_nonneg.2 (by positivity)) (hnnr i)), ?_⟩
  calc ∑ i, s i * ((nn i : ℝ)⁻¹ * (c i : ℝ))
      ≤ ∑ i, 1 / 2 * (c i : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ 1 := by
      have : ((∑ i, c i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hsum
      rw [← Finset.mul_sum, ← Int.cast_sum]
      linarith

end Coefficients

/-- Let `(X, Θ)` be log canonical, `(f, Σ, G)` a triple on `X` with `Supp Θ ⊆ G`, `A_i` a general
family of ample `ℚ`-divisors over `U` with respect to it and `0 ≤ s_i ≤ 1`. Then
`(X, Θ + ∑ s_i A_i)` is log canonical. -/
@[mmp "lem_bcv_general_ample_lc"]
public theorem isLogCanonical_add_sum_smul {k : Type u} [Field k] [PerfectField k]
    {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} {J : Type*}
    {T : J → LogResolutionTriple sX} {ι : Type*} [Fintype ι] {A : ι → QDivisor X}
    (hA : IsGeneralAmpleFamily sX π T A) {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    (hΘ : IsLogCanonical sX n K Θ) (j : J)
    (hsupp : ∀ P : Mori.PrimeDivisor X, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0)
    {s : ι → ℝ} (hs₀ : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1) :
    IsLogCanonical sX n K (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) := by
  classical
  obtain ⟨nn, H, hn2, heff, hample, hAeq, hj⟩ := hA
  obtain ⟨hHG, hY1⟩ := hj j
  obtain ⟨⟨hX, hΘb⟩, hK, hΘc, hΘd⟩ := id hΘ
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨hlvG, hYvar, hYsm, hfp, hfb, G0, -⟩ := (T j).isLogResolution
  haveI : IsLocallyNoetherian (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).1
  haveI : IsNormal (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).2
  haveI := hfp
  have hY : IsNormalVariety k ((T j).f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨H', hpull, hexc, hsnc⟩ := hY1
  have hHc : ∀ i, (H i).IsCartier := fun i => (hample i).fst
  have hH0 : ∀ i P, 0 ≤ (H i).coeff P := fun i P =>
    DivisorWithCoeffs.isEffective_iff_nonneg.1 (heff i) P
  have hAR : ∀ i, QDivisor.toRDivisor (A i) = ((nn i : ℝ)⁻¹) • Divisor.toRDivisor (H i) :=
    fun i => coeff_toRDivisor_toQDivisor_smul _ _ (hAeq i)
  have hDcoef : ∀ P, (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)).coeff P =
      Θ.coeff P + ∑ i, s i * ((nn i : ℝ)⁻¹ * ((H i).coeff P : ℝ)) := by
    intro P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, hAR]
    simp only [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
  have hStot : ∀ P, ((∑ i, H' i) + (T j).sigma).coeff P =
      ∑ i, (H' i).coeff P + (T j).sigma.coeff P := by
    intro P
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  have hsigma01 : ∀ P, (T j).sigma.coeff P = 0 ∨ (T j).sigma.coeff P = 1 :=
    (T j).isSNCDivisor_sigma.1
  have hH'coeff : ∀ i {Q : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor (T j).Y},
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hfb) Q = some E →
      (H' i).coeff E = (H i).coeff Q := fun i Q E hE => by
    obtain ⟨hB, hp⟩ := hpull i
    exact coeff_eq_of_transformPrimeDivisor_inverse hX hY hfb hE (hHc i) hp
  have hsum_le : ∀ Q : Mori.PrimeDivisor X, ∑ i, (H i).coeff Q ≤ 1 := by
    intro Q
    obtain ⟨E, hE⟩ := exists_transformPrimeDivisor_inverse_eq hX hY hfb Q
    have h1 := hsnc.1 E
    rw [hStot] at h1
    simp only [hH'coeff _ hE] at h1
    have hnn : 0 ≤ ∑ i, (H i).coeff Q := Finset.sum_nonneg fun i _ => hH0 i Q
    rcases hsigma01 E with h | h <;> rcases h1 with h1 | h1 <;> omega
  have hbd : IsBoundary (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) := by
    intro Q
    rw [hDcoef Q]
    have hΘQ := hΘb Q
    by_cases hall : ∀ i, (H i).coeff Q = 0
    · simpa [hall] using hΘQ
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hΘ0 : Θ.coeff Q = 0 := by
        by_contra h
        exact hsupp Q h (hHG i₀ Q hi₀)
      rw [hΘ0, zero_add]
      exact nonneg_and_sum_smul_inv_mul_le_one hn2 (fun i => hH0 i Q) hs₀ hs₁ (hsum_le Q)
  set D' : RDivisor X := Θ + ∑ i, s i • QDivisor.toRDivisor (A i) with hD'
  let cond : Mori.PrimeDivisor (T j).Y → Prop := fun P =>
    (birationalInverseTransform (T j).f hfb D').coeff P ≠ 0 ∨
      IsExceptionalPrimeDivisor sX (T j).f P
  have hcond : ∀ P, cond P → (((∑ i, H' i) + (T j).sigma).coeff P) ≠ 0 := by
    intro P hP
    rw [hStot]
    by_cases hex : IsExceptionalPrimeDivisor sX (T j).f P
    · have h0 : ∀ i, (H' i).coeff P = 0 := fun i => by
        by_contra h
        exact hexc i P h hex
      rw [Finset.sum_eq_zero fun i _ => h0 i, zero_add,
        (T j).coeff_sigma_eq_one_of_isExceptional P hex]
      exact one_ne_zero
    · have hP' : (birationalInverseTransform (T j).f hfb D').coeff P ≠ 0 :=
        hP.resolve_right hex
      obtain ⟨Q, hQ⟩ := exists_strict_transform_eq hX hn hY hfb hex
      have h2 : ∀ i, (H' i).coeff P = (H i).coeff Q := fun i => hH'coeff i hQ
      have hσ0 := hsigma01 P
      rw [DivisorWithCoeffs.coeff_apply, birationalInverseTransform_apply hX hY hfb hQ,
        ← DivisorWithCoeffs.coeff_apply, hD', hDcoef Q] at hP'
      simp only [h2]
      have hnn : 0 ≤ ∑ i, (H i).coeff Q := Finset.sum_nonneg fun i _ => hH0 i Q
      by_cases hall : ∀ i, (H i).coeff Q = 0
      · have hΘQ : Θ.coeff Q ≠ 0 := by
          intro h0
          apply hP'
          simp [hall, h0]
        have hσ1 : (T j).sigma.coeff P = 1 :=
          (T j).coeff_sigma_eq_one_of_birationalInverseTransform hfb P (by
            rw [DivisorWithCoeffs.coeff_apply, birationalInverseTransform_apply hX hY hfb hQ,
              ← DivisorWithCoeffs.coeff_apply]
            exact hsupp Q hΘQ)
        omega
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have := Finset.single_le_sum (f := fun i => (H i).coeff Q) (fun i _ => hH0 i Q)
          (Finset.mem_univ i₀)
        have := hH0 i₀ Q
        omega
  obtain ⟨G'', h01, hG''c, hsub⟩ := exists_divisor_coeff_eq_one_iff _ cond hcond
  have hlr : MMP.Flips.IsLogResolution sX D' (T j).f :=
    ⟨⟨hX, hbd⟩, hYvar, hYsm, hfp, hfb, G'', h01, hG''c,
      isSNCDivisor_of_support_subset hsnc h01 hsub⟩
  have hBc := isCartierCombination_sum_smul hHc hAR s
  have hKD : IsCartierCombination (Divisor.toRDivisor K + D') := by
    have e : Divisor.toRDivisor K + D' =
        (1 : ℝ) • (Divisor.toRDivisor K + Θ) + (1 : ℝ) • ∑ i, s i • QDivisor.toRDivisor (A i) := by
      rw [hD', one_smul, one_smul, add_assoc]
    rw [e]
    exact hΘc.smul_add_smul hBc 1 1
  refine isLogCanonical_of_isLogResolution sX hK hKD (T j).f hlr ?_
  intro hY' hb hp E hE a ha
  have hHE : ∀ i, (H' i).coeff E = 0 := fun i => by
    by_contra h
    exact hexc i E h ⟨hY', hb, hp, hE⟩
  let e := Fintype.equivFin ι
  have hμ : IsMultiplicityAlong sX (Θ - D')
      (fun j => -(s (e.symm j) * (nn (e.symm j) : ℝ)⁻¹)) (fun j => H (e.symm j))
      (ProperDivisorOver.mk ⟨(T j).Y, (T j).f, hY', hb, E⟩ hp).valuation
      (ProperDivisorOver.mk ⟨(T j).Y, (T j).f, hY', hb, E⟩ hp) 0 := by
    refine ⟨hX, ha.2.2.1, rfl, fun j => hHc _, ?_, fun j => H' (e.symm j), fun j => ?_, ?_⟩
    · rw [Equiv.sum_comp e.symm (fun i => (-(s i * (nn i : ℝ)⁻¹)) • Divisor.toRDivisor (H i)),
        hD', sub_add_cancel_left]
      simp only [hAR, smul_smul, neg_smul, Finset.sum_neg_distrib]
    · exact hpull (e.symm j)
    · simp [hHE]
  have h1 := IsDiscrepancy.sub_of_isMultiplicityAlong ha hμ
  have h2 := hΘd _ ha.2.2.1 _ h1
  linarith

end MMP.BCHM.IsGeneralAmpleFamily

end
