module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Negativity along contracted divisors persists near a boundary

Let `S` and `Y` be `ℚ`-factorial normal varieties, `μ : S ⤏ Y` a birational contraction,
`(W, p, q)` a common resolution of `μ` and `K` a divisor on `S`, with `K_Y = μ_* K`. For an
`ℝ`-divisor `Θ'` on `S` put `E_{Θ'} = p^*(K + Θ') - q^*(K_Y + μ_* Θ')`. If `E_Θ` has positive
coefficient along the strict transform on `W` of every prime divisor `G` of `S` with `μ_* G = 0`,
then so does `E_{Θ'}` for every `Θ'` with `Supp Θ' ⊆ Supp Θ` close enough to `Θ`.

All divisors involved are `ℝ`-Cartier since `S` and `Y` are `ℚ`-factorial, pull-back is linear
and `μ_*` is linear, so every coefficient of `E_{Θ'}` is an affine function of the coefficients
of `Θ'` along the finitely many components of `Θ`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.exists_forall_coeff_pullback_sub_pos`: the
  positivity of `E_Θ` along the strict transforms of the divisors contracted by `μ` persists
  for `Θ'` near `Θ` with `Supp Θ' ⊆ Supp Θ`.

## Implementation notes

The birational contraction is over an arbitrary base `U`, through `π : S ⟶ U` and
`π_Y : Y ⟶ U`. The divisor `K` is an arbitrary Weil divisor on `S`: that it is a canonical
divisor plays no role. As usual, `K_Y + μ_* Θ'` is written `μ_* (K + Θ')`, with `μ_*` the
birational transform `Mori.RationalMap.transformDivisor`.

The pull-backs are the `ℝ`-Cartier pull-backs `Flips.IsRCartierPullback`. In the hypothesis
they are given; in the conclusion the assertion is made for all pull-backs of `K + Θ'` and of
`μ_* (K + Θ')` (they exist and are unique, `S` and `Y` being `ℚ`-factorial).

A prime divisor `G` of `S` with `μ_* G = 0` is one with `transformPrimeDivisor μ G = none`, and its
strict transform on `W` is the prime divisor `G'` of `W` with `p_* G' = G`, that is
`transformPrimeDivisor p G' = some G`.

The space of `ℝ`-divisors carries no norm; `‖Θ' - Θ‖ < ε` is the sup-norm condition
`|coeff_P Θ' - coeff_P Θ| < ε` for every prime divisor `P`. Since `Θ' - Θ` is supported in the
finite set of components of `Θ`, all norms on these divisors are equivalent, so this is
equivalent to any norm condition up to changing `ε`. Supports are `Mori.DivisorWithCoeffs.supp`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

private lemma isCartierCombination_smul_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

private lemma isCartierCombination_zero' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩

private lemma isCartierCombination_single {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (P : MMP.Mori.PrimeDivisor X) (c : ℝ) :
    IsCartierCombination (Finsupp.single P c : RDivisor X) := by
  obtain ⟨m, hm, hC⟩ := hX.2 (Finsupp.single P 1)
  refine ⟨1, fun _ => c / m, fun _ => (m : ℤ) • Finsupp.single P 1, fun _ => hC, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext Q
  by_cases hQ : Q = P
  · subst hQ
    simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply]
    field_simp
  · simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
      Ne.symm hQ]

/-- On a `ℚ`-factorial variety every `ℝ`-divisor is an `ℝ`-combination of Cartier divisors. -/
private theorem isCartierCombination_of_isQFactorial {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => by
      simpa using isCartierCombination_smul_add ha hb 1 1)
    isCartierCombination_zero' (fun P _ => isCartierCombination_single hX P _)

private theorem isRCartierPullback_sum {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [IsNormal Z] {q : Z ⟶ Y} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (D : ι → RDivisor Y) (G : ι → RDivisor Z) (h : ∀ j ∈ s, IsRCartierPullback q (D j) (G j)) :
    IsRCartierPullback q (∑ j ∈ s, a j • D j) (∑ j ∈ s, a j • G j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0,
      by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have := IsRCartierPullback.smul_add_smul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (a j) 1
    simpa only [one_smul] using this

/-- If `G` is a pull-back of `D` and `E j` has pull-back `A j`, any pull-back of
`D + ∑ t j E j` is `G + ∑ t j A j`. -/
private theorem eq_add_sum_of_isRCartierPullback {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] {ι : Type*} (s : Finset ι) (t : ι → ℝ) {D : RDivisor X}
    {G : RDivisor Y} (hG : IsRCartierPullback f D G) (E : ι → RDivisor X) (A : ι → RDivisor Y)
    (hE : ∀ j ∈ s, IsRCartierPullback f (E j) (A j)) {G' : RDivisor Y}
    (hG' : IsRCartierPullback f (D + ∑ j ∈ s, t j • E j) G') :
    G' = G + ∑ j ∈ s, t j • A j := by
  have h := IsRCartierPullback.smul_add_smul hG (isRCartierPullback_sum s t E A hE) 1 1
  simp only [one_smul] at h
  exact IsRCartierPullback.eq f hG' h

/-- A positive lower bound on finitely many positive reals. -/
private theorem exists_pos_le_of_forall_pos {ι : Type*} (F : Finset ι) (δ : ι → ℝ)
    (h : ∀ i, 0 < δ i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ F, ε ≤ δ i := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨F.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun i _ => h i,
      fun i hi => Finset.inf'_le δ hi⟩

/-- The components of `Θ'` are components of `Θ` when `Supp Θ' ⊆ Supp Θ`. -/
private theorem coeff_ne_zero_of_supp_le {X : Scheme.{u}} {Θ Θ' : RDivisor X}
    (h : Θ'.supp ≤ Θ.supp) {P : MMP.Mori.PrimeDivisor X} (hP : Θ'.coeff P ≠ 0) :
    Θ.coeff P ≠ 0 := by
  have h1 : P.genericPoint ∈ Θ'.supp :=
    DivisorWithCoeffs.support_subset_supp hP (primeDivisor_genericPoint_mem_support P)
  obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp (h h1)
  rw [eq_of_genericPoint_mem_primeDivisor_support hPE]
  exact hE

open scoped Classical in
private theorem sum_single_apply {X : Scheme.{u}} (s : Finset (MMP.Mori.PrimeDivisor X))
    (t : MMP.Mori.PrimeDivisor X → ℝ) (Q : MMP.Mori.PrimeDivisor X) :
    (∑ P ∈ s, t P • Finsupp.single P (1 : ℝ) : RDivisor X) Q = if Q ∈ s then t Q else 0 := by
  classical
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

end Aux

/-- **Negativity along contracted divisors persists near a boundary.** Let `S`, `Y` be
`ℚ`-factorial normal varieties over `k`, `μ : S ⤏ Y` a birational contraction over `U`, `(W, p, q)`
a common resolution of `μ` and `K` a divisor on `S`. Let `Θ` be an `ℝ`-divisor on `S` such that
`p^*(K + Θ) - q^*(μ_*(K + Θ))` has positive coefficient along the strict transform on `W` of every
prime divisor of `S` contracted by `μ`. Then there is `ε > 0` such that the same holds for
`p^*(K + Θ') - q^*(μ_*(K + Θ'))`, for every `ℝ`-divisor `Θ'` with `Supp Θ' ⊆ Supp Θ` and
`|coeff_P Θ' - coeff_P Θ| < ε` for all prime divisors `P`. -/
@[mmp "lem_bqp_negativity_persists"]
public theorem IsBirationalContractionOver.exists_forall_coeff_pullback_sub_pos
    {k : Type u} [Field k] {S Y U W : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian S] [IsNormal S] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    (hS : Fourfold.IsQFactorial sS) (hY : Fourfold.IsQFactorial sY)
    {π : S ⟶ U} {πY : Y ⟶ U} {μ : S.RationalMap Y}
    (hμ : IsBirationalContractionOver π πY μ)
    {p : W ⟶ S} {q : W ⟶ Y} (hpq : IsCommonResolution sS sY μ p q)
    (K : Divisor S) {Θ : RDivisor S} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Θ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ)) qD)
    (hpos : ∀ (G' : Mori.PrimeDivisor W) (G : Mori.PrimeDivisor S),
      Mori.RationalMap.transformPrimeDivisor p.toRationalMap G' = some G →
      Mori.RationalMap.transformPrimeDivisor μ G = none → 0 < (pD - qD).coeff G') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Θ' : RDivisor S, Θ'.supp ≤ Θ.supp →
      (∀ P, |Θ'.coeff P - Θ.coeff P| < ε) →
      ∀ pD' qD' : RDivisor W,
        IsRCartierPullback p (Divisor.toRDivisor K + Θ') pD' →
        IsRCartierPullback q
          (Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ')) qD' →
        ∀ (G' : Mori.PrimeDivisor W) (G : Mori.PrimeDivisor S),
          Mori.RationalMap.transformPrimeDivisor p.toRationalMap G' = some G →
          Mori.RationalMap.transformPrimeDivisor μ G = none → 0 < (pD' - qD').coeff G' := by
  classical
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
  haveI : CompactSpace W :=
    haveI := hpq.isNormalVariety.1.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (p ≫ sS)
  have hAex : ∀ P : Mori.PrimeDivisor S, ∃ A : RDivisor W,
      IsRCartierPullback p (Finsupp.single P (1 : ℝ) : RDivisor S) A := fun P =>
    (existsUnique_isRCartierPullback p (isCartierCombination_single hS P 1)).exists
  have hBex : ∀ P : Mori.PrimeDivisor S, ∃ B : RDivisor W,
      IsRCartierPullback q (Mori.RationalMap.transformDivisor μ
        (Finsupp.single P (1 : ℝ) : RDivisor S)) B := fun P =>
    (existsUnique_isRCartierPullback q (isCartierCombination_of_isQFactorial hY _)).exists
  choose A hA using hAex
  choose B hB using hBex
  let c : Mori.PrimeDivisor W → Mori.PrimeDivisor S → ℝ := fun G' P => (A P - B P) G'
  let F : Finset (Mori.PrimeDivisor W) := Θ.support.biUnion fun P => (A P - B P).support
  let val : Mori.PrimeDivisor W → ℝ := fun G' => (pD - qD).coeff G'
  let Cond : Mori.PrimeDivisor W → Prop := fun G' => ∃ G : Mori.PrimeDivisor S,
    Mori.RationalMap.transformPrimeDivisor p.toRationalMap G' = some G ∧
      Mori.RationalMap.transformPrimeDivisor μ G = none
  let δ : Mori.PrimeDivisor W → ℝ := fun G' =>
    if Cond G' then val G' / (1 + ∑ P ∈ Θ.support, |c G' P|) else 1
  have hδ : ∀ G', 0 < δ G' := by
    intro G'
    by_cases h : Cond G'
    · obtain ⟨G, hG, hG0⟩ := h
      have hv : 0 < val G' := hpos G' G hG hG0
      have hs : 0 ≤ ∑ P ∈ Θ.support, |c G' P| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [δ, if_pos (show Cond G' from ⟨G, hG, hG0⟩)]
      positivity
    · simp [δ, h]
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_le_of_forall_pos F δ hδ
  refine ⟨ε, hε, fun Θ' hsupp hclose pD' qD' hpD' hqD' G' G hG hG0 => ?_⟩
  obtain ⟨t, htdef⟩ : ∃ t : Mori.PrimeDivisor S → ℝ,
      ∀ P, t P = Θ'.coeff P - Θ.coeff P := ⟨_, fun _ => rfl⟩
  have ht : Θ' = Θ + ∑ P ∈ Θ.support, t P • (Finsupp.single P (1 : ℝ) : RDivisor S) := by
    refine Finsupp.ext fun Q => ?_
    rw [Finsupp.add_apply, sum_single_apply]
    by_cases hQ : Q ∈ Θ.support
    · rw [if_pos hQ, htdef]
      simp [DivisorWithCoeffs.coeff_apply]
    · rw [if_neg hQ, add_zero]
      have h0 : Θ Q = 0 := by simpa using hQ
      by_contra hne
      have hne' : Θ'.coeff Q ≠ 0 := fun h =>
        hne (((DivisorWithCoeffs.coeff_apply Θ' Q).symm.trans h).trans h0.symm)
      exact coeff_ne_zero_of_supp_le hsupp hne' ((DivisorWithCoeffs.coeff_apply Θ Q).trans h0)
  have hK : Divisor.toRDivisor K + Θ' = (Divisor.toRDivisor K + Θ) +
      ∑ P ∈ Θ.support, t P • (Finsupp.single P (1 : ℝ) : RDivisor S) := by
    conv_lhs => rw [ht]
    abel
  have hpD'eq : pD' = pD + ∑ P ∈ Θ.support, t P • A P :=
    eq_add_sum_of_isRCartierPullback p Θ.support t hpD _ A (fun P _ => hA P) (hK ▸ hpD')
  have hqD'eq : qD' = qD + ∑ P ∈ Θ.support, t P • B P := by
    refine eq_add_sum_of_isRCartierPullback q Θ.support t hqD _ B (fun P _ => hB P) ?_
    have : Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ') =
        Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ) +
          ∑ P ∈ Θ.support, t P • Mori.RationalMap.transformDivisor μ
            (Finsupp.single P (1 : ℝ) : RDivisor S) := by
      rw [hK]
      simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_sum, map_smul]
    rw [← this]
    exact hqD'
  have hcoeff : (pD' - qD').coeff G' = val G' + ∑ P ∈ Θ.support, t P * c G' P := by
    rw [hpD'eq, hqD'eq]
    simp only [val, c, DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have hv : 0 < val G' := hpos G' G hG hG0
  rw [hcoeff]
  by_cases hF : G' ∈ F
  · have hle : ε ≤ δ G' := hεδ G' hF
    simp only [δ, if_pos (show Cond G' from ⟨G, hG, hG0⟩)] at hle
    have hs : 0 ≤ ∑ P ∈ Θ.support, |c G' P| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : ε * (1 + ∑ P ∈ Θ.support, |c G' P|) ≤ val G' := by
      rwa [le_div_iff₀ (by positivity)] at hle
    have h2 : |∑ P ∈ Θ.support, t P * c G' P| ≤ ε * ∑ P ∈ Θ.support, |c G' P| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [htdef]
      exact (hclose P).le
    have h3 := neg_abs_le (∑ P ∈ Θ.support, t P * c G' P)
    nlinarith
  · have : ∑ P ∈ Θ.support, t P * c G' P = 0 := by
      refine Finset.sum_eq_zero fun P hP => ?_
      have : c G' P = 0 := by
        by_contra hne
        exact hF (Finset.mem_biUnion.2 ⟨P, hP, Finsupp.mem_support_iff.2 hne⟩)
      rw [this, mul_zero]
    rw [this, add_zero]
    exact hv

end MMP.BCHM.RationalMap
