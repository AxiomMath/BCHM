module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
Helpers of card `lem_bsl_bad_plt_construction`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_bad_plt_construction` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_bad_plt_construction

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open MMP.Resolution MMP.Intersection TopologicalSpace




section Numerical

variable {k : Type} [Field k] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

theorem exists_isRIntersectionNumber_aux {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber k sX D r L C x :=
  MMP.Flips.exists_isRIntersectionNumber (k := k) hD C

theorem isRIntersectionNumber_zero_aux (C : ProperCurve sX) :
    IsRIntersectionNumber k sX 0 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

theorem isCartierCombination_add_smul_aux {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

theorem eq_zero_of_isNumericallyTrivialOver_aux {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver k sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber k sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero_aux C)





end Numerical

section Triple




/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf_aux {k : Type} [Field k]
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of k)) (U : X.Opens) (Δ : RDivisor X)
    (h : (reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢


end Triple

section Family



end Family

section CoeffAnalysis

/-- Coefficientwise analysis of `(1 - ε) (D - T) + ε (Δ - T) + ∑ sᵢ Hᵢ / nᵢ`: the `Hᵢ` are reduced
without common components and outside the support of `Δ`, `D` is supported in the support of `Δ`
and `T` has coefficient `1` in both `D` and `Δ`. -/
theorem coeff_analysis_aux {Q : Type*} [DecidableEq Q] (T : Q) {m : ℕ}
    (n : Fin m → ℕ) (hn : ∀ i, 2 ≤ n i) (h : Fin m → Q → ℤ) (h0 : ∀ i q, 0 ≤ h i q)
    (h1 : ∀ q, ∑ i, h i q ≤ 1) (Δn D : Q → ℝ) (hΔ0 : ∀ q, 0 ≤ Δn q) (hΔT : Δn T = 1)
    (hD0 : ∀ q, 0 ≤ D q) (hDT : D T = 1) (hDΔ : ∀ q, D q ≠ 0 → Δn q ≠ 0)
    (hhΔ : ∀ i q, h i q ≠ 0 → Δn q = 0) {d : ℝ} (hd : 0 < d)
    (hdΔ : ∀ q, Δn q ≠ 0 → d ≤ Δn q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {γ : ℝ} (hγ : 0 < γ) (s : Fin m → ℝ)
    (hs0 : ∀ i, γ ≤ s i) (M : ℝ) (hM : ∀ i, (n i : ℝ) ≤ M) (hMpos : 0 < M) :
    (∀ q, 0 ≤ (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0)) ∧
    (∀ q, ((Δn q ≠ 0 ∧ q ≠ T) ∨ ∃ i, h i q ≠ 0) →
      min (ε * d) (γ / M) ≤
        (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0) +
          ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) ∧
    (∀ q, ¬ ((Δn q ≠ 0 ∧ q ≠ T) ∨ ∃ i, h i q ≠ 0) →
      (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0) +
          ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0) ∧
    (∀ i q, h i q ≠ 0 → min (ε * d) (γ / M) ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) ∧
    (∀ q, 0 ≤ ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) := by
  classical
  have hγs : ∀ i, 0 ≤ s i := fun i => (hγ.le).trans (hs0 i)
  have hnpos : ∀ i, (0 : ℝ) < n i := fun i => by
    have := hn i
    exact_mod_cast (by omega : 0 < n i)
  have hterm0 : ∀ i q, 0 ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := fun i q =>
    mul_nonneg (hγs i) (mul_nonneg (inv_nonneg.mpr (hnpos i).le) (by exact_mod_cast h0 i q))
  have hsum0 : ∀ q, 0 ≤ ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := fun q =>
    Finset.sum_nonneg fun i _ => hterm0 i q
  have ht1 : ∀ q, 0 ≤ D q - if q = T then 1 else 0 := fun q => by
    by_cases hq : q = T
    · subst hq; simp [hDT]
    · simp [hq, hD0 q]
  have ht2 : ∀ q, 0 ≤ Δn q - if q = T then 1 else 0 := fun q => by
    by_cases hq : q = T
    · subst hq; simp [hΔT]
    · simp [hq, hΔ0 q]
  have hε1' : 0 ≤ 1 - ε := by linarith
  -- if `h i q ≠ 0` then it is `1` and all other `h j q` vanish
  have hone : ∀ i q, h i q ≠ 0 → h i q = 1 ∧ ∀ j, j ≠ i → h j q = 0 := by
    intro i q hi
    have hi1 : 1 ≤ h i q := by have := h0 i q; omega
    have hle : h i q + ∑ j ∈ Finset.univ.erase i, h j q ≤ 1 := by
      have e := Finset.add_sum_erase Finset.univ (fun j => h j q) (Finset.mem_univ i)
      have := h1 q
      omega
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, h j q := Finset.sum_nonneg fun j _ => h0 j q
    have hi_eq : h i q = 1 := by omega
    refine ⟨hi_eq, fun j hj => ?_⟩
    have hjle : h j q ≤ ∑ j ∈ Finset.univ.erase i, h j q :=
      Finset.single_le_sum (f := fun j => h j q) (fun j _ => h0 j q)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have := h0 j q
    omega
  have hbeta_h : ∀ i q, h i q ≠ 0 → min (ε * d) (γ / M) ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := by
    intro i q hi
    obtain ⟨hi1, -⟩ := hone i q hi
    rw [hi1]
    have h1 : γ / M ≤ s i * (n i : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (hs0 i) (inv_anti₀ (hnpos i) (hM i)) (inv_nonneg.mpr hMpos.le) (hγs i)
    calc min (ε * d) (γ / M) ≤ γ / M := min_le_right _ _
      _ ≤ s i * (n i : ℝ)⁻¹ := h1
      _ = s i * ((n i : ℝ)⁻¹ * ((1 : ℤ) : ℝ)) := by simp
  refine ⟨fun q => ?_, fun q hq => ?_, fun q hq => ?_, hbeta_h, hsum0⟩
  · have := ht1 q
    have := ht2 q
    positivity
  · rcases hq with ⟨hΔq, hqT⟩ | ⟨i, hi⟩
    · have hz : ∀ i, h i q = 0 := fun i => by
        by_contra hne
        exact hΔq (hhΔ i q hne)
      have hD : D q ≥ 0 := hD0 q
      have : ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hz i]
      rw [this, add_zero]
      have h2 : d ≤ Δn q := hdΔ q hΔq
      simp only [hqT, if_false, sub_zero]
      calc min (ε * d) (γ / M) ≤ ε * d := min_le_left _ _
        _ ≤ ε * Δn q := mul_le_mul_of_nonneg_left h2 hε0.le
        _ ≤ (1 - ε) * D q + ε * Δn q := by nlinarith [mul_nonneg hε1' hD]
    · have := hbeta_h i q hi
      have h3 := ht1 q
      have h4 := ht2 q
      have h5 : s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) ≤ ∑ j, s j * ((n j : ℝ)⁻¹ * (h j q : ℝ)) :=
        Finset.single_le_sum (f := fun j => s j * ((n j : ℝ)⁻¹ * (h j q : ℝ)))
          (fun j _ => hterm0 j q) (Finset.mem_univ i)
      have h6 : 0 ≤ (1 - ε) * (D q - if q = T then 1 else 0) := mul_nonneg hε1' h3
      have h7 : 0 ≤ ε * (Δn q - if q = T then 1 else 0) := mul_nonneg hε0.le h4
      linarith
  · push Not at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hz : ∀ i, h i q = 0 := hq2
    have : ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hz i]
    rw [this, add_zero]
    by_cases hqT : q = T
    · subst hqT
      simp [hDT, hΔT]
    · have hΔq : Δn q = 0 := by
        by_contra hne
        exact hqT (hq1 hne)
      have hDq : D q = 0 := by
        by_contra hne
        exact hDΔ q hne hΔq
      simp [hqT, hΔq, hDq]

end CoeffAnalysis

section LipschitzCore

/-- The coefficientwise Lipschitz estimate. -/
theorem lipschitz_core_aux {Q : Type*} {m : ℕ} (a : Fin m → Q → ℝ)
    (ha0 : ∀ j q, 0 ≤ a j q) (ha1 : ∀ q, ∑ j, a j q ≤ 1 / 2) (x : Q → ℝ) (c : ℝ)
    (hx : ∀ q, |x q| ≤ c) (hc : 0 ≤ c) (Ps : Finset Q) (t : Q → Fin m → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (q : Q) :
    |(1 - ε) * x q + ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤
      (1 + ∑ P ∈ Ps, ∑ j, |t P j|) * c := by
  set Tm : ℝ := ∑ P ∈ Ps, ∑ j, |t P j| with hTm
  have hTm0 : 0 ≤ Tm := Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hτ : ∀ j, |∑ P ∈ Ps, x P * t P j| ≤ c * Tm := by
    intro j
    calc |∑ P ∈ Ps, x P * t P j| ≤ ∑ P ∈ Ps, |x P * t P j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ Ps, c * ∑ j', |t P j'| := by
        refine Finset.sum_le_sum fun P _ => ?_
        rw [abs_mul]
        have : |t P j| ≤ ∑ j', |t P j'| :=
          Finset.single_le_sum (f := fun j' => |t P j'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
        exact mul_le_mul (hx P) this (abs_nonneg _) hc
      _ = c * Tm := by rw [hTm, Finset.mul_sum]
  have h2 : |∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤ c * Tm * (1 / 2) := by
    calc |∑ j, (∑ P ∈ Ps, x P * t P j) * a j q|
        ≤ ∑ j, |(∑ P ∈ Ps, x P * t P j) * a j q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * Tm * a j q := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (ha0 j q)]
        exact mul_le_mul_of_nonneg_right (hτ j) (ha0 j q)
      _ = c * Tm * ∑ j, a j q := (Finset.mul_sum _ _ _).symm
      _ ≤ c * Tm * (1 / 2) := mul_le_mul_of_nonneg_left (ha1 q) (mul_nonneg hc hTm0)
  have h3 : |(1 - ε) * x q| ≤ (1 - ε) * c := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)]
    exact mul_le_mul_of_nonneg_left (hx q) (by linarith)
  have h4 : |ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤ ε * (c * Tm * (1 / 2)) := by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left h2 hε0.le
  calc |(1 - ε) * x q + ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q|
      ≤ |(1 - ε) * x q| + |ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| := abs_add_le _ _
    _ ≤ (1 - ε) * c + ε * (c * Tm * (1 / 2)) := add_le_add h3 h4
    _ ≤ (1 + Tm) * c := by nlinarith [mul_nonneg hc hTm0]

end LipschitzCore

section ModuleIdentities



theorem sum_smul_comm_aux {Q M : Type*} [AddCommGroup M] [Module ℝ M] {r : ℕ}
    (PP : Finset Q) (N : Q → ℝ) (t : Q → Fin r → ℝ) (a : Fin r → M) :
    ∑ j, (∑ P ∈ PP, N P * t P j) • a j = ∑ P ∈ PP, N P • ∑ j, t P j • a j := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

end ModuleIdentities

section Aux




end Aux

end Helpers_lem_bsl_bad_plt_construction
