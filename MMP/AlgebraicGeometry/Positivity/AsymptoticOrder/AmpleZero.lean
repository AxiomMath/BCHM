module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderZeroOffSupport
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Ample divisors have asymptotic order zero

Let `X` be a smooth projective variety over `ℂ`, `A` an ample `ℝ`-divisor on `X` and `E` a
divisor over `X`. Then the asymptotic order `o_E(A) = inf {ord_E(A') | A' ∈ |A|_ℚ}` vanishes.

## Main results

* `Mori.DivisorOver.asymptoticOrder_eq_zero_of_isRelativelyAmple`: `o_E(A) = 0` for an ample
  `ℝ`-divisor `A`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism
`sX : X ⟶ Spec ℂ`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX` and projectivity is
`IsGrothendieckProjective sX`. The instances `IsLocallyNoetherian X`, `CompactSpace X` and
`IsNormal X` follow from these and are assumed because the asymptotic order is stated under them.
Ampleness of `A` is `Flips.IsRelativelyAmple` for `sX`: a positive real combination of ample
Cartier divisors. The divisor `E` over `X` is a `Mori.DivisorOver`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
  [CompactSpace X] [IsNormal X]

include sX

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety (D : RDivisor X) :
    Flips.IsCartierCombination D := by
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

private theorem ord_zero' (E : DivisorOver ℂ sX) : E.ord (0 : RDivisor X) = 0 := by
  have := ord_smul_add_smul E (isCartierCombination_of_isSmoothVariety (sX := sX) 0)
    (isCartierCombination_of_isSmoothVariety (sX := sX) 0) 0 0
  simpa using this

private theorem ord_sum' {ι : Type*} (E : DivisorOver ℂ sX) (s : Finset ι) (w : ι → ℝ)
    (B : ι → RDivisor X) : E.ord (∑ i ∈ s, w i • B i) = ∑ i ∈ s, w i * E.ord (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_zero']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    have := ord_smul_add_smul E (isCartierCombination_of_isSmoothVariety (sX := sX) (B i))
      (isCartierCombination_of_isSmoothVariety (sX := sX) (∑ i ∈ s, w i • B i)) (w i) 1
    simpa only [one_smul, one_mul] using this

end Aux

private theorem exists_nat_pos_mul_rat_eq_int {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * q i = z := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨c * (q i).num, ?_⟩
  have := Rat.mul_den_eq_num (q i)
  rw [hc]
  push_cast
  linear_combination (c : ℚ) * this

/-- For a finite set `F` and a finite family `f`, there is `c ≥ 1` with `∑ j, |f j P| ≤ c - 1`
for every `P ∈ F`. -/
public theorem exists_one_le_abs_sum_le {ι κ : Type*} [Fintype κ] (F : Finset ι) (f : κ → ι → ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ P ∈ F, ∑ j, |f j P| ≤ c - 1 := by
  refine ⟨1 + ∑ P ∈ F, ∑ j, |f j P|, ?_, fun P hP => ?_⟩
  · have : 0 ≤ ∑ P ∈ F, ∑ j, |f j P| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · rw [add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun P => ∑ j, |f j P|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hP

/-- If `∑ j, |h j| ≤ c - 1`, `0 ≤ d j ≤ η` for all `j`, and `c * η < v`, then
`0 ≤ v * 1 + ∑ j, d j * h j`. -/
public theorem add_sum_mul_nonneg_of_abs_sum_le {m : ℕ} (d h : Fin m → ℝ) {η c v : ℝ}
    (hη : 0 < η) (hd₀ : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j ≤ η) (hc : ∑ j, |h j| ≤ c - 1)
    (hv : c * η < v) : 0 ≤ v * 1 + ∑ j, d j * h j := by
  have h₁ : ∀ j, -(η * |h j|) ≤ d j * h j := fun j => by
    have : |d j * h j| ≤ η * |h j| := by
      rw [abs_mul, abs_of_nonneg (hd₀ j)]
      exact mul_le_mul_of_nonneg_right (hd₁ j) (abs_nonneg _)
    linarith [neg_abs_le (d j * h j)]
  have h₂ : -(η * ∑ j, |h j|) ≤ ∑ j, d j * h j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => h₁ j
  have h₃ := mul_le_mul_of_nonneg_left hc hη.le
  nlinarith

/-- `v * o' + ∑ j, d j * o j ≤ η * (∑ j, |o j| + 2 * c * |o'|)` when `0 < v ≤ 2 * c * η` and
`0 ≤ d j ≤ η`. -/
public theorem mul_add_sum_mul_le_mul_add {m : ℕ} (o : Fin m → ℝ) (o' : ℝ) (d : Fin m → ℝ)
    {η c v : ℝ} (hv₀ : 0 < v) (hv : v ≤ 2 * c * η) (hd₀ : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j ≤ η) :
    v * o' + ∑ j, d j * o j ≤ η * (∑ j, |o j| + 2 * c * |o'|) := by
  have t₁ : v * o' ≤ 2 * c * η * |o'| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos hv₀]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  have t₂ : ∑ j, d j * o j ≤ ∑ j, η * |o j| :=
    Finset.sum_le_sum fun j _ => (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hd₀ j)]
      exact mul_le_mul_of_nonneg_right (hd₁ j) (abs_nonneg _))
  rw [← Finset.mul_sum] at t₂
  nlinarith

/-- **Ample divisors have asymptotic order zero.** Let `X` be a smooth projective variety over
`ℂ` with structure morphism `sX`, `A` an ample `ℝ`-divisor on `X` and `E` a divisor over `X`.
Then `o_E(A) = 0`. -/
@[mmp "lem_nak_order_ample_zero"]
public theorem asymptoticOrder_eq_zero_of_isRelativelyAmple {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (hX : IsGrothendieckProjective sX) (E : DivisorOver ℂ sX) {A : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) :
    E.asymptoticOrder A = 0 := by
  classical
  haveI : IsProper sX := hX.isProper
  haveI : IsIntegral X := inferInstance
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI hBv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed _
  have hfs : sX ≫ 𝟙 (Spec (.of ℂ)) = sX := Category.comp_id _
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hBn : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := ⟨hBv, inferInstance⟩
  have hKl : ∀ L : Divisor X, L.IsCartier →
      Flips.IsRelativelyAmple sX (Divisor.toRDivisor L) → Flips.IsRelativelyAmpleCartier sX L :=
    (Flips.relativelyAmple_basics (k := ℂ) (X := Spec (.of ℂ)) (Y := X) sX (𝟙 _) hXn hBn sX
      hfs).2.2.2.2.1
  have hCart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC := isCartierCombination_of_isSmoothVariety (sX := sX)
  obtain ⟨m, a, H, hm, ha, hH, hAeq⟩ := id hA
  have key : ∀ ε : ℝ, 0 < ε → E.asymptoticOrder A ≤ ENNReal.ofReal ε := by
    intro ε hε
    let F : Finset (PrimeDivisor X) := Finset.univ.biUnion fun j => (H j).support
    let S : Divisor X := ∑ P ∈ F, Finsupp.single P (1 : ℤ)
    have hSP : ∀ P, (S P : ℝ) = if P ∈ F then 1 else 0 := by
      intro P
      simp [S, Finsupp.finset_sum_apply, Finsupp.single_apply]
    have hHP : ∀ j P, P ∉ F → (H j P : ℝ) = 0 := by
      intro j P hP
      have : P ∉ (H j).support := fun h => hP (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩)
      simp [Finsupp.notMem_support_iff.1 this]
    obtain ⟨c, hc1, hcP⟩ := exists_one_le_abs_sum_le F fun j P => ((H j P : ℤ) : ℝ)
    let B : Option (Fin m) → RDivisor X := fun
      | none => Divisor.toRDivisor S
      | some j => Divisor.toRDivisor (H j)
    let C₁ : ℝ :=
      ∑ j, |E.ord (Divisor.toRDivisor (H j))| + 2 * c * |E.ord (Divisor.toRDivisor S)|
    have hc0 : 0 < c := by linarith
    have hC₁ : 0 ≤ C₁ := by positivity
    obtain ⟨δ, hδ, hδamp⟩ := Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
      (𝟙 (Spec (.of ℂ))) hXn hBn sX hfs hA B (fun i => hCC _)
    set η : ℝ := min (δ / (4 * c)) (ε / (C₁ + 1)) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η ≤ δ / (4 * c) := min_le_left _ _
    have hη2 : η * C₁ ≤ ε := by
      have h1 : η ≤ ε / (C₁ + 1) := min_le_right _ _
      have h2 : η * (C₁ + 1) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have hηδ : 4 * c * η ≤ δ := by
      have := mul_le_mul_of_nonneg_left hη1 (by positivity : (0 : ℝ) ≤ 4 * c)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    choose b hb1 hb2 using fun j => exists_rat_btwn (show a j - η < a j by linarith)
    have hab : ∀ j, 0 ≤ a j - b j ∧ a j - b j ≤ η :=
      fun j => ⟨by linarith [hb2 j], by linarith [hb1 j]⟩
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn
      (show c * η < 2 * c * η by nlinarith [mul_pos hc0 hη0])
    have hv0 : (0 : ℝ) < v := lt_trans (mul_pos hc0 hη0) hv1
    let w : Option (Fin m) → ℝ := fun
      | none => (v : ℝ)
      | some j => a j - b j
    have hw : ∀ i, |w i| < δ := by
      intro i
      cases i with
      | none =>
        show |(v : ℝ)| < δ
        rw [abs_of_pos hv0]
        nlinarith
      | some j =>
        show |a j - b j| < δ
        rw [abs_of_pos (by linarith [hb2 j])]
        nlinarith [mul_pos hc0 hη0, hb1 j]
    have hamp := hδamp (fun i => - w i) (fun i => by simpa [abs_neg] using hw i)
    let q : Option (Fin m) → ℚ := fun
      | none => v
      | some j => b j
    obtain ⟨N, hN, hz⟩ := exists_nat_pos_mul_rat_eq_int q
    choose z hz using hz
    have hzR : ∀ i, (z i : ℝ) = N * (q i : ℝ) := fun i => by
      have := congrArg (fun r : ℚ => (r : ℝ)) (hz i)
      simpa using this.symm
    have hneg : ∑ i, (fun i => - w i) i • B i = - ∑ i, w i • B i := by
      simp [neg_smul, Finset.sum_neg_distrib]
    let DN : Divisor X := ∑ j, z (some j) • H j - z none • S
    have hDN : Divisor.toRDivisor DN = (N : ℝ) • (A + ∑ i, (fun i => - w i) i • B i) := by
      rw [hAeq, hneg, Fintype.sum_option]
      have e1 : ∑ j, ((z (some j) : ℤ) : ℝ) • Divisor.toRDivisor (H j) =
          (N : ℝ) • (∑ j, a j • Divisor.toRDivisor (H j) -
            ∑ j, w (some j) • B (some j)) := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hzR]
        simp only [q, w, B]
        module
      simp only [DN, map_sub, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      rw [e1, hzR none]
      simp only [q, w, B]
      module
    have hampN : Flips.IsRelativelyAmple sX (Divisor.toRDivisor DN) := by
      rw [hDN]
      obtain ⟨m₂, r, L, hm₂, hr, hL, heq⟩ := hamp
      refine ⟨m₂, fun j => N * r j, L, hm₂, fun j => mul_pos (by exact_mod_cast hN) (hr j), hL, ?_⟩
      have : A + ∑ i, (fun i => - w i) i • B i = ∑ j, r j • Divisor.toRDivisor (L j) := heq
      rw [this, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
    have hDNamp := hKl DN (hCart DN) hampN
    set x : X := E.f E.E.genericPoint with hx
    obtain ⟨m', hm', M, hMamp, hMeff, hMlin, hMdisj⟩ :=
      Flips.IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp
        (S := Spec (.of ℂ)) hDNamp (T := {x}) (Set.finite_singleton x)
    have hMsupp : ¬ (E.center : Set X) ⊆ ((Divisor.toRDivisor M).supp : Set X) := by
      intro hsub
      have hxc : x ∈ (E.center : Set X) := by
        rw [DivisorOver.coe_center]
        refine subset_closure ⟨E.E.genericPoint, ?_, rfl⟩
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
      have := hsub hxc
      rw [SetLike.mem_coe, Divisor.supp_toRDivisor] at this
      exact Set.disjoint_left.1 hMdisj rfl this
    have hM0 : (0 : RDivisor X) ≤ Divisor.toRDivisor M :=
      Finsupp.le_def.2 fun P => by
        have h : (0 : ℤ) ≤ M P := hMeff P
        exact (Int.cast_nonneg h : (0 : ℝ) ≤ (M P : ℝ))
    have hord0 : E.ord (Divisor.toRDivisor M) = 0 :=
      ord_eq_zero_of_not_center_subset_supp E hM0 hMsupp
    let Kr : ℝ := (m' : ℝ) * N
    have hK0 : 0 < Kr := by
      have : (0 : ℝ) < m' := by exact_mod_cast hm'
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    let R : RDivisor X := ∑ i, w i • B i
    let A' : RDivisor X := (1 / Kr) • Divisor.toRDivisor M + R
    have hRP : ∀ P, 0 ≤ R P := by
      intro P
      show 0 ≤ (∑ i, w i • B i) P
      rw [Finsupp.finset_sum_apply, Fintype.sum_option]
      have e0 : (B none) P = (S P : ℝ) := rfl
      have ej : ∀ j, (B (some j)) P = (H j P : ℝ) := fun j => rfl
      simp only [Finsupp.smul_apply, smul_eq_mul, e0, ej]
      by_cases hP : P ∈ F
      · rw [hSP, if_pos hP]
        exact add_sum_mul_nonneg_of_abs_sum_le (fun j => a j - b j) (fun j => (H j P : ℝ))
          hη0 (fun j => (hab j).1) (fun j => (hab j).2) (hcP P hP) hv1
      · rw [hSP, if_neg hP]
        simp [hHP _ P hP]
    have hA'0 : 0 ≤ A' := by
      refine Finsupp.le_def.2 fun P => ?_
      show (0 : ℝ) ≤ (1 / Kr) * (M P : ℝ) + R P
      have h : (0 : ℤ) ≤ M P := hMeff P
      have : (0 : ℝ) ≤ (M P : ℝ) := Int.cast_nonneg h
      have := hRP P
      positivity
    obtain ⟨φ, hφ⟩ := hMlin
    have hprin : Divisor.toRDivisor (principalDivisor φ) =
        Divisor.toRDivisor M - Kr • (A - R) := by
      rw [← hφ, map_sub, map_nsmul, hDN, hneg, ← sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
    have hlin : A'.QLinearlyEquivalent A := by
      refine ⟨1, fun _ => ((1 : ℚ) / ((m' : ℚ) * N)), fun _ => φ, ?_⟩
      simp only [Fin.sum_univ_one]
      rw [hprin]
      push_cast
      calc A' - A = (1 / Kr) • Divisor.toRDivisor M - (A - R) := by
            simp only [A']; module
        _ = _ := by
            rw [smul_sub, smul_smul, one_div_mul_cancel hK0.ne', one_smul]
    have hmem : A' ∈ A.rationalLinearSystem := ⟨hA'0, hlin⟩
    have hordA' : E.ord A' = ∑ i, w i * E.ord (B i) := by
      have := ord_smul_add_smul E (hCC (Divisor.toRDivisor M)) (hCC R) (1 / Kr) 1
      rw [one_smul, hord0, mul_zero, one_mul, zero_add] at this
      rw [show A' = (1 / Kr) • Divisor.toRDivisor M + R from rfl, this]
      exact ord_sum' E Finset.univ w B
    have hbound : E.ord A' ≤ ε := by
      rw [hordA', Fintype.sum_option]
      calc _ ≤ η * C₁ :=
            mul_add_sum_mul_le_mul_add (fun j => E.ord (Divisor.toRDivisor (H j)))
              (E.ord (Divisor.toRDivisor S)) (fun j => a j - b j) hv0 hv2.le
              (fun j => (hab j).1) (fun j => (hab j).2)
        _ ≤ ε := hη2
    calc E.asymptoticOrder A ≤ ENNReal.ofReal (E.ord A') := iInf₂_le A' hmem
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hbound
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  simpa using key ε hε

end MMP.Mori.DivisorOver
