module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.CompleteIntersection.CycleThroughCurve
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreeIntegral
public import MMP.AlgebraicGeometry.Intersection.EffectiveCurveDegreeNonneg
public import MMP.AlgebraicGeometry.Intersection.CurveIntersectionNumberDegree
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor

/-!
# A pseudo-effective divisor of degree zero is numerically trivial

Let `X` be a smooth projective variety of dimension `n` over `ℂ` and `H` an ample Cartier divisor
on `X` (for instance a hyperplane class `𝒪_X(H) ≅ ι^* 𝒪(1)` of a closed immersion
`ι : X ⟶ ℙᴺ_ℂ`). If `P` is a pseudo-effective `ℝ`-divisor on `X` whose degree
`deg_H(P) = (P · H^{n-1})` vanishes, then `P ≡ 0`: `P` is `ℝ`-Cartier and `P · C = 0` for every
proper integral curve `C ⊆ X`.

## Main results

* `IsPseudoEffectiveOver.isWeilNumericallyEquivalentOver_zero_of_hyperplaneDegree_eq_zero`:
  `deg_H(P) = 0` for a pseudo-effective `P` implies `P ≡ 0` over `Spec ℂ`.

## Implementation notes

In [Nakayama] `H` is the hyperplane class of a closed immersion `ι : X ⟶ ℙᴺ_ℂ`; the argument
only uses that `H` is ample, so the statement is made for an ample Cartier divisor `H`
(`Flips.IsRelativelyAmpleCartier` along the structure morphism). The hyperplane class is ample by
`Positivity.isAmple_pullback_projectiveSpaceTwistingSheaf`.

The degree `hyperplaneDegree` takes a bound `topologicalKrullDim X ≤ n`; here `n` is the dimension
of `X`, which is needed: for `n > dim X` the degree vanishes identically. Numerical triviality over
`Spec ℂ` is `Flips.IsWeilNumericallyEquivalentOver` for the structure morphism `sX`, compared with
`0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama], V.1.12
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Flips

section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- Every divisor on a smooth variety is Cartier. -/
private theorem isCartier_of_smooth (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX]
    (D : Divisor X) : D.IsCartier :=
  (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1 D

/-- The degree of a divisor along a proper curve, as an additive map. -/
private noncomputable def curveDegHom (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsProper sX]
    (C : ProperCurve sX) : Divisor X →+ ℤ where
  toFun D := D.degreeOn ℂ sX C.ι C.dim_le (isCartier_of_smooth sX D)
  map_zero' := Divisor.degreeOn_zero' ℂ sX C.ι C.dim_le
  map_add' E E' := Divisor.degreeOn_add ℂ sX C.ι C.dim_le E E' _ _

/-- The degree of an `ℝ`-divisor along a proper curve, as a linear form. -/
private noncomputable def curveDeg (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX] [IsProper sX]
    (C : ProperCurve sX) : RDivisor X →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun Q : PrimeDivisor X =>
    ((curveDegHom sX C (Finsupp.single Q 1) : ℤ) : ℝ)

private theorem curveDeg_toRDivisor (C : ProperCurve sX) (B : Divisor X) :
    curveDeg sX C (Divisor.toRDivisor B) = (curveDegHom sX C B : ℝ) := by
  classical
  let ψ : Divisor X →+ ℝ :=
    (curveDeg sX C).toAddMonoidHom.comp (Divisor.toRDivisor : Divisor X →+ RDivisor X)
  have key : ψ = (Int.castAddHom ℝ).comp (curveDegHom sX C) := by
    refine Finsupp.addHom_ext fun P c => ?_
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
    congr 1
    simp only [ψ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    have hs : Divisor.toRDivisor (Finsupp.single P (1 : ℤ)) = Finsupp.single P (1 : ℝ) := by
      ext E
      rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hs]
    simp only [curveDeg, Finsupp.linearCombination_single, one_smul]
    rfl
  exact DFunLike.congr_fun key B

private theorem curveDeg_principal [CompactSpace X] (C : ProperCurve sX)
    (φ : (RationalFunctions X)ˣ) :
    curveDeg sX C (Divisor.toRDivisor (principalDivisor φ)) = 0 := by
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  rw [curveDeg_toRDivisor]
  have := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sX C.ι C.dim_le
    (isCartier_of_smooth sX (principalDivisor φ)) ⟨φ, by rw [sub_zero]⟩
  simp only [curveDegHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, this, Int.cast_zero]

private theorem curveDeg_eq_of_qLinearlyEquivalent [CompactSpace X] (C : ProperCurve sX)
    {D D' : RDivisor X} (h : D.QLinearlyEquivalent D') :
    curveDeg sX C D = curveDeg sX C D' := by
  obtain ⟨k, q, φ, hDD⟩ := h
  have : curveDeg sX C (D - D') = 0 := by
    rw [hDD, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, curveDeg_principal, smul_zero]
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- Any presentation of an `ℝ`-divisor computes the degree along a proper curve. -/
private theorem eq_curveDeg_of_isRIntersectionNumber (C : ProperCurve sX) {D : RDivisor X}
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (h : IsRIntersectionNumber ℂ sX D r L C x) : x = curveDeg sX C D := by
  obtain ⟨hL, d, hD, hd, hx⟩ := h
  rw [hx, hD, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, curveDeg_toRDivisor, smul_eq_mul]
  have h1 := (hd j).eq_degreeOn
  have : curveDegHom sX C (L j) = d j := h1.symm
  rw [this]

/-- Every `ℝ`-divisor on a smooth variety is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_smooth (sX : X ⟶ Spec (.of ℂ)) [IsSmoothVariety ℂ sX]
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨m₁, r₁, L₁, hL₁, rfl⟩ := h₁
    obtain ⟨m₂, r₂, L₂, hL₂, rfl⟩ := h₂
    refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append L₁ L₂, fun j => ?_, ?_⟩
    · refine Fin.addCases (motive := fun j => (Fin.append L₁ L₂ j).IsCartier)
        (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i) j
    · rw [Fin.sum_univ_add]
      simp
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1, fun _ => isCartier_of_smooth sX _, ?_⟩
    ext Q
    simp only [Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    change (Finsupp.single P r) Q = r * ((((Finsupp.single P (1 : ℤ)) Q : ℤ) : ℝ))
    by_cases hPQ : P = Q
    · subst hPQ
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, hPQ]

/-- If every proper curve has degree `0` against `P`, then `P ≡ 0`. -/
private theorem isWeilNumericallyEquivalentOver_zero_of_forall_curveDeg_eq_zero {P : RDivisor X}
    (hz : ∀ C : ProperCurve sX, curveDeg sX C P = 0) :
    MMP.Flips.IsWeilNumericallyEquivalentOver ℂ sX sX P 0 := by
  refine ⟨isCartierCombination_of_smooth sX _, isCartierCombination_of_smooth sX _,
    fun C _ m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  rw [eq_curveDeg_of_isRIntersectionNumber C h₁, eq_curveDeg_of_isRIntersectionNumber C h₂,
    sub_zero, hz C, map_zero]

/-- The one-fold intersection number along a curve is the degree. -/
private theorem intersectionNumberOn_one_eq_degreeOn {Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hdim : topologicalKrullDim Z ≤ 1) (N : Divisor X) (hN : N.IsCartier) :
    Divisor.intersectionNumberOn ℂ sX i 1 hdim (fun _ => N) (fun _ => hN) =
      N.degreeOn ℂ sX i hdim hN := by
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := hN.isInvertibleModule_divisorialSheaf
  exact sheafIntersectionNumber_one_eq_degreeOn ℂ sX i hdim N.divisorialSheaf

private theorem curveDegHom_single_nonneg [CompactSpace X] (C : ProperCurve sX) (Q : PrimeDivisor X)
    (hC : C.point ∉ DivisorWithCoeffs.supp (Finsupp.single Q (1 : ℤ) : Divisor X)) :
    0 ≤ curveDegHom sX C (Finsupp.single Q 1) := by
  have h0 : (0 : Divisor X) ≤ Finsupp.single Q 1 := by
    intro P
    by_cases h : Q = P
    · subst h; simp
    · simp [Finsupp.single_apply, h]
  have := MMP.Mori.Divisor.intersectionNumberOn_nonneg_of_isEffective ℂ sX C.ι C.dim_le
    (isCartier_of_smooth sX (Finsupp.single Q 1))
    (DivisorWithCoeffs.isEffective_iff_nonneg.mpr h0) (by
      intro hsub
      apply hC
      apply hsub
      rw [C.range_ι]
      exact subset_closure rfl)
  rw [intersectionNumberOn_one_eq_degreeOn] at this
  exact this

private theorem curveDeg_nonneg_of_nonneg [CompactSpace X] (C : ProperCurve sX) {E : RDivisor X}
    (hE : 0 ≤ E) (hC : C.point ∉ E.supp) : 0 ≤ curveDeg sX C E := by
  rw [curveDeg, Finsupp.linearCombination_apply]
  refine Finset.sum_nonneg fun Q hQ => ?_
  have hEQ : 0 ≤ E Q := by simpa using hE Q
  refine smul_nonneg hEQ ?_
  have : (0 : ℤ) ≤ curveDegHom sX C (Finsupp.single Q 1) := by
    refine curveDegHom_single_nonneg C Q fun hmem => hC ?_
    obtain ⟨E', hE', hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    have hQE' : Q = E' := by
      by_contra hne
      exact hE' (DivisorWithCoeffs.coeff_single_of_ne hne 1)
    subst hQE'
    exact DivisorWithCoeffs.support_subset_supp (Finsupp.mem_support_iff.mp hQ) hx
  exact_mod_cast this

/-- The generic point of `X` lies in the support of no divisor. -/
private theorem genericPoint_notMem_supp [IsIntegral X] {R : Type*} [Zero R]
    (E : DivisorWithCoeffs R X) : genericPoint X ∉ E.supp := by
  intro h
  obtain ⟨Q, -, hQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  have hQ' : genericPoint X ∈ closure ({Q.genericPoint} : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hQ
    exact hQ
  have h1 : Order.coheight Q.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint Q
  have hspec : Q.genericPoint ⤳ genericPoint X := specializes_iff_mem_closure.mpr hQ'
  have hspec' : genericPoint X ⤳ Q.genericPoint :=
    (genericPoint_spec X).specializes (Set.mem_univ _)
  have heq : Q.genericPoint = genericPoint X := (hspec.antisymm hspec').eq
  rw [heq] at h1
  have : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec X).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

private theorem toRDivisor_nonneg {B : Divisor X} (h : 0 ≤ B) : 0 ≤ Divisor.toRDivisor B := by
  intro E
  have h1 : (0 : ℤ) ≤ B E := h E
  have h2 := Divisor.coeff_toRDivisor B E
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [h2]
  exact_mod_cast h1

section Pseff

variable [IrreducibleSpace X] [CompactSpace X]

/-- A pseudo-effective `ℝ`-divisor has non-negative degree along every proper curve which lies in
none of the supports `F k` of a suitable sequence of proper closed subsets. -/
private theorem exists_closedSeq {H : Divisor X} (hH : MMP.Flips.IsRelativelyAmpleCartier sX H)
    {P : RDivisor X} (hP : P.IsPseudoEffectiveOver sX) :
    ∃ F : ℕ → Set X, (∀ k, IsClosed (F k)) ∧ (∀ k, F k ≠ Set.univ) ∧
      ∀ C : ProperCurve sX, (∀ k, C.point ∉ F k) → 0 ≤ curveDeg sX C P := by
  classical
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  have hA : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hex : ∀ k : ℕ, ∃ E : RDivisor X, 0 ≤ E ∧
      (P + (1 / ((k : ℝ) + 1)) • Divisor.toRDivisor H).QLinearlyEquivalent E := by
    intro k
    have hbig := hP.2 _ hA (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm, H', hH'0, -, E', hE'0, hQ⟩ :=
      hbig.exists_qLinearlyEquivalent_inv_smul_add_nonneg
    exact ⟨_, add_nonneg (smul_nonneg (by positivity) (toRDivisor_nonneg hH'0)) hE'0, hQ⟩
  choose E hE0 hEQ using hex
  refine ⟨fun k => ((E k).supp : Set X), fun k => DivisorWithCoeffs.isClosed_supp _,
    fun k h => ?_, ?_⟩
  · apply genericPoint_notMem_supp (E k)
    have h' : ((E k).supp : Set X) = Set.univ := h
    have : genericPoint X ∈ ((E k).supp : Set X) := by rw [h']; exact Set.mem_univ _
    exact this
  · intro C hC
    set c := curveDeg sX C (Divisor.toRDivisor H)
    have hk : ∀ k : ℕ, 0 ≤ curveDeg sX C P + (1 / ((k : ℝ) + 1)) * c := by
      intro k
      have := curveDeg_nonneg_of_nonneg C (hE0 k) (hC k)
      rw [← curveDeg_eq_of_qLinearlyEquivalent C (hEQ k), map_add, map_smul, smul_eq_mul] at this
      exact this
    have hlim := (tendsto_const_nhds (x := curveDeg sX C P)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c)
    have := ge_of_tendsto' hlim hk
    simpa using this

end Pseff

section Multilinear

/-- Intersection numbers of Cartier divisors are additive in each slot. -/
private theorem intersectionNumberOn_update_add' {Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] (d : ℕ) (hd : topologicalKrullDim Z ≤ d)
    (D : Fin d → Divisor X) (hD : ∀ j, (D j).IsCartier) (j : Fin d) {A B : Divisor X}
    (hA : A.IsCartier) (hB : B.IsCartier) (hAB : D j = A + B) :
    Divisor.intersectionNumberOn ℂ sX i d hd D hD =
      Divisor.intersectionNumberOn ℂ sX i d hd (Function.update D j A)
          (by intro t; rcases eq_or_ne t j with rfl | h <;> simp_all) +
        Divisor.intersectionNumberOn ℂ sX i d hd (Function.update D j B)
          (by intro t; rcases eq_or_ne t j with rfl | h <;> simp_all) := by
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := fun j => (hD j).isInvertibleModule_divisorialSheaf
  haveI := hA.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  unfold Divisor.intersectionNumberOn
  simp only [Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  rw [intersectionNumber_update_tensor ℂ sX i d hd j (fun t => (D t).divisorialSheaf)
    A.divisorialSheaf B.divisorialSheaf
    (eqToIso (congrArg Divisor.divisorialSheaf hAB) ≪≫ (hA.divisorialSheafTensorIso hB).symm)]
  haveI := isInvertible_update (fun t => (D t).divisorialSheaf) j A.divisorialSheaf
  haveI := isInvertible_update (fun t => (D t).divisorialSheaf) j B.divisorialSheaf
  have hA' : ∀ t, (Function.update D j A t).IsCartier := by
    intro t; rcases eq_or_ne t j with rfl | h <;> simp_all
  have hB' : ∀ t, (Function.update D j B t).IsCartier := by
    intro t; rcases eq_or_ne t j with rfl | h <;> simp_all
  haveI := fun t => (hA' t).isInvertibleModule_divisorialSheaf
  haveI := fun t => (hB' t).isInvertibleModule_divisorialSheaf
  congr 1
  · refine intersectionNumber_congr_family ℂ sX i d hd ?_
    funext t; rcases eq_or_ne t j with rfl | h <;> simp [*]
  · refine intersectionNumber_congr_family ℂ sX i d hd ?_
    funext t; rcases eq_or_ne t j with rfl | h <;> simp [*]

/-- Intersection numbers of Cartier divisors depend only on the family of divisors. -/
private theorem intersectionNumberOn_congr' {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    {d : ℕ} {hd : topologicalKrullDim Z ≤ d}
    {D D' : Fin d → Divisor X} (hD : ∀ j, (D j).IsCartier) (h : D = D') :
    Divisor.intersectionNumberOn ℂ sX i d hd D hD =
      Divisor.intersectionNumberOn ℂ sX i d hd D' (h ▸ hD) := by
  subst h; rfl

/-- Intersection numbers of Cartier divisors are homogeneous in each slot. -/
private theorem intersectionNumberOn_eq_mul_of_eq_nsmul' {Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] (d : ℕ) (hd : topologicalKrullDim Z ≤ d)
    (D : Fin d → Divisor X) (hD : ∀ j, (D j).IsCartier) (j : Fin d) {A : Divisor X}
    (hA : A.IsCartier) (n : ℕ) (h : D j = n • A) :
    Divisor.intersectionNumberOn ℂ sX i d hd D hD =
      n * Divisor.intersectionNumberOn ℂ sX i d hd (Function.update D j A)
          (by intro t; rcases eq_or_ne t j with rfl | h <;> simp_all) := by
  induction n generalizing D with
  | zero =>
    have h0 := intersectionNumberOn_update_add' (sX := sX) i d hd D hD j
      (Divisor.isCartier_zero (X := X)) (Divisor.isCartier_zero (X := X)) (by simpa using h)
    have h1 : Function.update D j 0 = D := by
      funext t; rcases eq_or_ne t j with rfl | h' <;> simp [*]
    rw [intersectionNumberOn_congr' (sX := sX) i _ h1] at h0
    simp only [CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    have hn : (n • A).IsCartier := hA.nsmul n
    rw [intersectionNumberOn_update_add' (sX := sX) i d hd D hD j hn hA (by rw [h, succ_nsmul])]
    rw [ih (Function.update D j (n • A)) _ (by simp)]
    simp only [Function.update_idem]
    push_cast; ring

/-- `(N · (pH)^{m+1}) = p^{m+1} (N · H^{m+1})`. -/
private theorem intersectionNumberOn_cons_nsmul (m p : ℕ)
    (hd : topologicalKrullDim X ≤ ((m + 2 : ℕ) : WithBot ℕ∞)) {N H : Divisor X}
    (hN : N.IsCartier) (hH : H.IsCartier)
    (hf : ∀ j, ((Fin.cons N fun _ => p • H : Fin (m + 2) → Divisor X) j).IsCartier)
    (hf' : ∀ j : Fin (m + 2), ((if (j : ℕ) = 0 then N else H : Divisor X)).IsCartier) :
    Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hd
        (Fin.cons N fun _ => p • H : Fin (m + 2) → Divisor X) hf =
      (p : ℤ) ^ (m + 1) * Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hd
        (fun j : Fin (m + 2) => if (j : ℕ) = 0 then N else H) hf' := by
  classical
  let fam : Finset (Fin (m + 2)) → Fin (m + 2) → Divisor X := fun s j =>
    if (j : ℕ) = 0 then N else if j ∈ s then p • H else H
  have hfam : ∀ s j, (fam s j).IsCartier := by
    intro s j
    simp only [fam]
    split_ifs
    exacts [hN, hH.nsmul p, hH]
  have key : ∀ s : Finset (Fin (m + 2)), (∀ j ∈ s, (j : ℕ) ≠ 0) →
      Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hd (fam s) (hfam s) =
        (p : ℤ) ^ s.card * Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hd (fam ∅) (hfam ∅) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha0 : (a : ℕ) ≠ 0 := hs a (Finset.mem_insert_self a s)
      have ha0' : a ≠ 0 := fun h => ha0 (by simp [h])
      have h1 := intersectionNumberOn_eq_mul_of_eq_nsmul' (sX := sX) (𝟙 X) (m + 2) hd
        (fam (insert a s)) (hfam _) a hH p (by simp [fam, ha0'])
      have h2 : Function.update (fam (insert a s)) a H = fam s := by
        funext t
        rcases eq_or_ne t a with rfl | h'
        · simp [fam, ha0', ha]
        · simp [Function.update_of_ne h', fam, h']
      rw [h1, intersectionNumberOn_congr' (sX := sX) (𝟙 X) _ h2,
        ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)), Finset.card_insert_of_notMem ha]
      push_cast; ring
  have hs0 : ∀ j ∈ (Finset.univ.erase (0 : Fin (m + 2))), (j : ℕ) ≠ 0 := by
    intro j hj h
    exact (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have := key _ hs0
  have hcard : (Finset.univ.erase (0 : Fin (m + 2))).card = m + 1 := by simp
  rw [hcard] at this
  have e1 : (Fin.cons N fun _ => p • H : Fin (m + 2) → Divisor X) =
      fam (Finset.univ.erase 0) := by
    funext j
    refine Fin.cases ?_ (fun t => ?_) j
    · simp [fam]
    · simp [fam, Fin.succ_ne_zero]
  have e2 : (fun j : Fin (m + 2) => if (j : ℕ) = 0 then N else H) = fam ∅ := by
    funext j; simp [fam]
  rw [intersectionNumberOn_congr' (sX := sX) (𝟙 X) hf e1, this,
    intersectionNumberOn_congr' (sX := sX) (𝟙 X) hf' e2]

end Multilinear

section Weighted

/-- **The cycle through a curve, expanded over an `ℝ`-divisor of degree zero.** -/
private theorem exists_weighted_identity [CompactSpace X]
    (hproj : MMP.Mori.IsProjectiveVariety ℂ sX)
    (m : ℕ) (hdim : topologicalKrullDim X = ((m + 2 : ℕ) : WithBot ℕ∞)) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) (C : ProperCurve sX)
    {ι : Type} [Countable ι] (F : ι → Set X) (hFc : ∀ i, IsClosed (F i))
    (hF : ∀ i, F i ≠ Set.univ) (P : RDivisor X)
    (hdeg : hyperplaneDegree sX (m + 2) hdim.le H P = 0) :
    ∃ e : ℕ, 0 < e ∧ ∃ Z : OneCycle ℤ sX, 0 ≤ Z ∧
      (∀ D ∈ Z.support, D ≠ C ∧ ∀ i, D.point ∉ F i) ∧
      (e : ℝ) * curveDeg sX C P + ∑ D ∈ Z.support, (Z D : ℝ) * curveDeg sX D P = 0 := by
  classical
  haveI := hproj
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨p, hp, e, he, Z, hZ0, hZD, hid⟩ :=
    MMP.Mori.Divisor.exists_oneCycle_intersectionNumberOn_nsmul_eq_of_forall_notMem ℂ sX m hdim
      hH C F hFc hF
  refine ⟨e, he, Z, hZ0, hZD, ?_⟩
  have hQ : ∀ Q : PrimeDivisor X, (e : ℝ) * (curveDegHom sX C (Finsupp.single Q 1) : ℝ) +
      ∑ D ∈ Z.support, (Z D : ℝ) * (curveDegHom sX D (Finsupp.single Q 1) : ℝ) =
      (p : ℝ) ^ (m + 1) * (Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hdim.le
        (fun j : Fin (m + 2) => if (j : ℕ) = 0 then Finsupp.single Q 1 else H)
        (fun _ => isCartier_of_smooth sX _) : ℝ) := by
    intro Q
    have h := hid (Finsupp.single Q 1) (isCartier_of_smooth sX _)
    rw [intersectionNumberOn_cons_nsmul (sX := sX) m p hdim.le (isCartier_of_smooth sX _) hH.1 _
      (fun _ => isCartier_of_smooth sX _)] at h
    simp only [intersectionNumberOn_one_eq_degreeOn, Finsupp.sum] at h
    have h' : ((p : ℤ) ^ (m + 1) * Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hdim.le
        (fun j : Fin (m + 2) => if (j : ℕ) = 0 then Finsupp.single Q 1 else H)
        (fun _ => isCartier_of_smooth sX _) : ℤ) =
        (e : ℤ) * curveDegHom sX C (Finsupp.single Q 1) +
          ∑ D ∈ Z.support, Z D * curveDegHom sX D (Finsupp.single Q 1) := h
    have := congrArg (fun z : ℤ => (z : ℝ)) h'
    push_cast at this
    linarith
  have hlin : ∀ P' : RDivisor X, (e : ℝ) * curveDeg sX C P' +
      ∑ D ∈ Z.support, (Z D : ℝ) * curveDeg sX D P' =
      (p : ℝ) ^ (m + 1) * hyperplaneDegree sX (m + 2) hdim.le H P' := by
    intro P'
    induction P' using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      linarith
    | single Q b =>
      have e2 : ∀ D : ProperCurve sX, curveDeg sX D (Finsupp.single Q b) =
          b * (curveDegHom sX D (Finsupp.single Q 1) : ℝ) := by
        intro D
        simp [curveDeg, Finsupp.linearCombination_single]
      have e3 : hyperplaneDegree sX (m + 2) hdim.le H (Finsupp.single Q b) =
          b * (Divisor.intersectionNumberOn ℂ sX (𝟙 X) (m + 2) hdim.le
            (fun j : Fin (m + 2) => if (j : ℕ) = 0 then Finsupp.single Q 1 else H)
            (fun _ => isCartier_of_smooth sX _) : ℝ) := by
        simp [hyperplaneDegree, Finsupp.linearCombination_single]
      rw [e2, e3]
      simp only [e2]
      have h4 : (e : ℝ) * (b * (curveDegHom sX C (Finsupp.single Q 1) : ℝ)) +
          ∑ D ∈ Z.support, (Z D : ℝ) * (b * (curveDegHom sX D (Finsupp.single Q 1) : ℝ)) =
          b * ((e : ℝ) * (curveDegHom sX C (Finsupp.single Q 1) : ℝ) +
            ∑ D ∈ Z.support, (Z D : ℝ) * (curveDegHom sX D (Finsupp.single Q 1) : ℝ)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, hQ Q]
      ring
  rw [hlin, hdeg, mul_zero]

end Weighted

section DimOne

variable [IrreducibleSpace X] [CompactSpace X]

/-- On a variety of dimension one, a proper curve is the whole variety. -/
private theorem point_eq_genericPoint_of_dim_one
    (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) (C : ProperCurve sX) :
    C.point = genericPoint X := by
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  have h1 : topologicalKrullDim (closure ({C.point} : Set X)) = 1 := by
    rw [← C.dim_eq, ← topologicalKrullDim_support_eq,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
  by_contra hne
  have hne' : closure ({C.point} : Set X) ≠ Set.univ := by
    intro h
    apply hne
    have : genericPoint X ∈ closure ({C.point} : Set X) := by rw [h]; exact Set.mem_univ _
    exact ((specializes_iff_mem_closure.2 this).antisymm
      ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  have hlt := MMP.topologicalKrullDim_lt_of_subset_of_ne (T := Set.univ)
    (IrreducibleSpace.isIrreducible_univ X) isClosed_closure (Set.subset_univ _) hne' (by
      rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdim]
      intro h
      have h' : ((1 : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
      exact ENat.coe_ne_top 1 (WithBot.coe_injective h'))
  rw [h1, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdim] at hlt
  exact lt_irrefl _ hlt

/-- On a variety of dimension one, the degree along a proper curve is the one-fold intersection
number on `X`. -/
private theorem curveDegHom_eq_intersectionNumberOn_of_dim_one
    (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) (C : ProperCurve sX)
    (N H : Divisor X) :
    curveDegHom sX C N = Divisor.intersectionNumberOn ℂ sX (𝟙 X) 1 hdim.le
      (fun j : Fin 1 => if (j : ℕ) = 0 then N else H) (fun _ => by
        split_ifs <;> exact isCartier_of_smooth sX _) := by
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  have hpt := point_eq_genericPoint_of_dim_one hdim C
  have hclos : closure ({C.point} : Set X) = Set.univ := by
    rw [hpt]
    exact (genericPoint_spec X).def
  have hrange : (TopologicalSpace.Closeds.closure (Set.range (𝟙 X : X ⟶ X)) : TopologicalSpace.Closeds X) =
      TopologicalSpace.Closeds.closure {C.point} := by
    apply SetLike.coe_injective
    simp only [TopologicalSpace.Closeds.coe_closure, hclos]
    simp
  have hk : C.ι.ker = (𝟙 X : X ⟶ X).ker := by
    have : C.ι.ker = Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure {C.point}) :=
      Scheme.IdealSheafData.ker_subschemeι _
    rw [this, Scheme.Hom.ker_eq_vanishingIdeal_closure_range, hrange]
  haveI := IsClosedImmersion.isIso_lift C.ι (𝟙 X) hk
  let e : X ≅ C.scheme := asIso (IsClosedImmersion.lift C.ι (𝟙 X) hk.le)
  have he : e.hom ≫ C.ι = 𝟙 X := IsClosedImmersion.lift_fac _ _ _
  have hfam : (fun j : Fin 1 => if (j : ℕ) = 0 then N else H) = fun _ => N := by
    funext j
    simp [Fin.val_eq_zero j]
  rw [intersectionNumberOn_congr' (sX := sX) (𝟙 X) _ hfam,
    intersectionNumberOn_one_eq_degreeOn (sX := sX) (𝟙 X) hdim.le N (isCartier_of_smooth sX N)]
  haveI : IsProper ((𝟙 X : X ⟶ X) ≫ sX) := by rw [Category.id_comp]; infer_instance
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := (isCartier_of_smooth sX N).isInvertibleModule_divisorialSheaf
  exact (MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp ℂ sX (𝟙 X) C.ι hdim.le C.dim_le e he
    N.divisorialSheaf).symm

/-- On a variety of dimension one, the degree along a proper curve is the hyperplane degree. -/
private theorem curveDeg_eq_hyperplaneDegree_of_dim_one
    (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) (H : Divisor X) (C : ProperCurve sX)
    (P : RDivisor X) : curveDeg sX C P = hyperplaneDegree sX 1 hdim.le H P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single Q b =>
    simp only [curveDeg, hyperplaneDegree, Finsupp.linearCombination_single]
    congr 1
    have := curveDegHom_eq_intersectionNumberOn_of_dim_one hdim C (Finsupp.single Q 1) H
    exact_mod_cast this

end DimOne

section HigherDim

variable [IrreducibleSpace X] [CompactSpace X]

/-- In dimension at least two, a pseudo-effective `ℝ`-divisor of degree zero has degree zero along
every proper curve. -/
private theorem curveDeg_eq_zero_of_dim_ge_two (m : ℕ)
    (hdim : topologicalKrullDim X = ((m + 2 : ℕ) : WithBot ℕ∞)) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) {P : RDivisor X}
    (hP : P.IsPseudoEffectiveOver sX) (hdeg : hyperplaneDegree sX (m + 2) hdim.le H P = 0)
    (C : ProperCurve sX) : curveDeg sX C P = 0 := by
  classical
  have hproj : MMP.Mori.IsProjectiveVariety ℂ sX :=
    (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).2
      ⟨inferInstance, (isProjective_iff_isProjectiveMorphism_of_isAffine sX).1 hP.1⟩
  obtain ⟨F, hFc, hF, hnn⟩ := exists_closedSeq hH hP
  -- step 1: every proper curve has non-positive degree
  have step1 : ∀ C : ProperCurve sX, curveDeg sX C P ≤ 0 := by
    intro C
    obtain ⟨e, he, Z, hZ0, hZD, hid⟩ :=
      exists_weighted_identity hproj m hdim hH C F hFc hF P hdeg
    have hs : 0 ≤ ∑ D ∈ Z.support, (Z D : ℝ) * curveDeg sX D P :=
      Finset.sum_nonneg fun D hD =>
        mul_nonneg (by exact_mod_cast (by simpa using hZ0 D : (0 : ℤ) ≤ Z D))
          (hnn D (hZD D hD).2)
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    by_contra hpos
    have hpos' : 0 < curveDeg sX C P := not_le.mp hpos
    nlinarith
  -- step 2
  obtain ⟨e, he, Z, hZ0, hZD, hid⟩ :=
    exists_weighted_identity hproj m hdim hH C F hFc hF P hdeg
  have hzero : ∀ D ∈ Z.support, (Z D : ℝ) * curveDeg sX D P = 0 := by
    intro D hD
    have h1 := step1 D
    have h2 := hnn D (hZD D hD).2
    rw [le_antisymm h1 h2, mul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero] at hid
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  exact (mul_eq_zero.mp hid).resolve_left he'

end HigherDim

end Aux

/-- **A pseudo-effective divisor of degree zero is numerically trivial.** Let `X` be a smooth
projective variety of dimension `n ≥ 1` over `ℂ` with structure morphism `sX`, `H` an ample
Cartier divisor on `X` and `P` a pseudo-effective `ℝ`-divisor with `deg_H(P) = 0`. Then `P ≡ 0`
over `Spec ℂ`. -/
@[mmp "lem_nud_pseff_degree_zero_trivial"]
public theorem IsPseudoEffectiveOver.isWeilNumericallyEquivalentOver_zero_of_hyperplaneDegree_eq_zero
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X] [CompactSpace X]
    {n : ℕ} (hdim : topologicalKrullDim X = n) (hn : 0 < n) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) {P : RDivisor X}
    (hP : P.IsPseudoEffectiveOver sX) (hdeg : hyperplaneDegree sX n hdim.le H P = 0) :
    MMP.Flips.IsWeilNumericallyEquivalentOver ℂ sX sX P 0 := by
  refine isWeilNumericallyEquivalentOver_zero_of_forall_curveDeg_eq_zero fun C => ?_
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    rw [curveDeg_eq_hyperplaneDegree_of_dim_one hdim H C P]
    exact hdeg
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact curveDeg_eq_zero_of_dim_ge_two m hdim hH hP hdeg C

end MMP.Mori.RDivisor

end
