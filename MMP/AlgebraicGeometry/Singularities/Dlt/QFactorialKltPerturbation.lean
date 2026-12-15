module
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentre
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity

/-!
# Perturbing a `ℚ`-factorial dlt pair to a klt pair

Let `(X, Δ)` be a divisorially log terminal (dlt) pair with `X` `ℚ`-factorial, and let
`S = ⌊Δ⌋` be its reduced part. For every `0 < ε ≤ 1` the pair `(X, Δ - εS)` is Kawamata log
terminal (klt): since `S` is `ℚ`-Cartier, `K_X + Δ - εS` is `ℝ`-Cartier, the divisor
`0 ≤ Δ - εS ≤ Δ` is a boundary, and every log discrepancy of `(X, Δ - εS)` is positive.

## Main results

* `IsDivisoriallyLogTerminal.isKawamataLogTerminal_sub_smul_roundDown`: for a `ℚ`-factorial dlt
  pair `(X, Δ)` and `0 < ε ≤ 1`, the pair `(X, Δ - ε⌊Δ⌋)` is klt.

## Implementation notes

The variety `X` is defined over an arbitrary perfect field `k`, whereas [BCHM] works over `ℂ`;
perfectness is what lets the log smooth locus of a dlt pair compute log discrepancies.

The klt condition `Flips.IsKawamataLogTerminal` is stated relative to a choice of canonical divisor
`K` of `X`. Since `X` is `ℚ`-factorial, `K + Δ - ε⌊Δ⌋` is `ℝ`-Cartier for every canonical divisor
`K`, so the conclusion holds for every such `K`.

Since `(X, Δ)` is dlt, there is a closed set `Z ⊆ X` such that `(X ∖ Z, Δ|_{X ∖ Z})` is log smooth
and every divisor over `X` with centre in `Z` has positive log discrepancy with respect to
`(X, Δ)`. Write `a_ℓ(F, B)` for the log discrepancy of a divisor `F` over `X` with respect to
`(X, B)`. If the centre of `F` lies in `Z`, then `a_ℓ(F, Δ - ε⌊Δ⌋) ≥ a_ℓ(F, Δ) > 0`, because the
multiplicity of the effective `ℝ`-Cartier divisor `ε⌊Δ⌋` along `F` is nonnegative. Otherwise `F`
is restricted to the log smooth pair `(X ∖ Z, Δ|_{X ∖ Z})`, whose simple normal crossing divisor
still contains the support of `(Δ - ε⌊Δ⌋)|_{X ∖ Z}`; every coefficient of `Δ - ε⌊Δ⌋` is less than
one, so a non-positive log discrepancy would force a component of coefficient one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open scoped WithZero

/-! ### Coefficients of `Δ - ε⌊Δ⌋` -/

section Coefficients

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private lemma coeff_sub_smul_roundDown' (Δ : RDivisor X) (ε : ℝ) (P : MMP.Mori.PrimeDivisor X) :
    (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P =
      Δ.coeff P - ε * (⌊Δ.coeff P⌋ : ℝ) := by
  rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
    DivisorWithCoeffs.coeff_roundDown, smul_eq_mul]

private lemma coeff_sub_smul_roundDown_nonneg' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) (hb1 : Δ.coeff P ≤ 1) {ε : ℝ} (hε₁ : ε ≤ 1) :
    0 ≤ (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P := by
  rw [coeff_sub_smul_roundDown']
  rcases hb1.lt_or_eq with h | h
  · simpa [Int.floor_eq_zero_iff.mpr ⟨hb0, h⟩] using hb0
  · rw [h, Int.floor_one, Int.cast_one, mul_one]
    linarith

private lemma coeff_sub_smul_roundDown_lt_one' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) (hb1 : Δ.coeff P ≤ 1) {ε : ℝ} (hε₀ : 0 < ε) :
    (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P < 1 := by
  rw [coeff_sub_smul_roundDown']
  rcases hb1.lt_or_eq with h | h
  · simpa [Int.floor_eq_zero_iff.mpr ⟨hb0, h⟩] using h
  · rw [h, Int.floor_one, Int.cast_one, mul_one]
    linarith

private lemma coeff_sub_smul_roundDown_ne_zero' {Δ : RDivisor X} {P : MMP.Mori.PrimeDivisor X}
    (hb0 : 0 ≤ Δ.coeff P) {ε : ℝ}
    (h : (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P ≠ 0) :
    Δ.coeff P ≠ 0 := by
  intro h0
  apply h
  rw [coeff_sub_smul_roundDown', h0]
  simp

end Coefficients

/-! ### `ℝ`-Cartier divisors on a `ℚ`-factorial variety -/

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private lemma isCartierCombination_single' {k : Type u} [Field k] {sX : X ⟶ Spec (.of k)}
    (hX : Fourfold.IsQFactorial sX) (P : MMP.Mori.PrimeDivisor X) (c : ℝ) :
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
private theorem isCartierCombination_of_isQFactorial' {k : Type u} [Field k]
    {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX) (D : RDivisor X) :
    IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => by
      simpa using ha.smul_add_smul hb 1 1)
    IsCartierCombination.zero (fun P _ => isCartierCombination_single' hX P _)

end Cartier

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A `ℚ`-factorial divisorially log terminal pair `(X, Δ)` perturbs to a Kawamata log terminal
pair: for `0 < ε ≤ 1` and every canonical divisor `K` of `X`, the pair `(X, Δ - ε⌊Δ⌋)` is klt. -/
@[mmp "lem_bcv_dlt_klt_perturbation"]
public theorem IsDivisoriallyLogTerminal.isKawamataLogTerminal_sub_smul_roundDown {Δ : RDivisor X}
    (h : IsDivisoriallyLogTerminal sX Δ) (hX : MMP.Fourfold.IsQFactorial sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    IsKawamataLogTerminal sX n K
      (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)) := by
  classical
  have hXn : IsNormalVariety k sX := h.toIsLogPair.isNormalVariety
  have hbd := h.isBoundary
  have hlt : ∀ P, (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P < 1 :=
    fun P => coeff_sub_smul_roundDown_lt_one' (hbd P).1 (hbd P).2 hε₀
  have hnn : ∀ P, 0 ≤ (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P :=
    fun P => coeff_sub_smul_roundDown_nonneg' (hbd P).1 (hbd P).2 hε₁
  refine ⟨⟨hXn, fun P => ⟨hnn P, (hlt P).le⟩⟩, hK,
    isCartierCombination_of_isQFactorial' hX _, ?_⟩
  intro F _ b hb
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, hF, E, ω, m, r, L, hEv, hωK, hw⟩ := id ha
  have ha' : IsDiscrepancy sX n K
      (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)) E.valuation a := by
    rw [hEv]
    exact ha
  obtain ⟨Z, hZlog, hZpos⟩ := h.exists_closeds
  by_cases hc : (E.center : Set X) ⊆ Z
  · -- the centre lies in `Z`
    obtain ⟨M, hMpos, hMC⟩ := hX.2 (DivisorWithCoeffs.roundDown Δ)
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hpres : Δ - (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)) =
        ∑ _j : Fin 1, (ε / M) • Divisor.toRDivisor ((M : ℤ) • DivisorWithCoeffs.roundDown Δ) := by
      rw [sub_sub_cancel, Fin.sum_univ_one]
      ext P
      simp [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_smul]
      field_simp
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum (r := fun _ : Fin 1 => ε / M)
      (L := fun _ => (M : ℤ) • DivisorWithCoeffs.roundDown Δ) (fun _ => hMC) hpres hXn
      (Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation E) (E := E) rfl
    have h1 := IsDiscrepancy.sub_of_isMultiplicityAlong ha' hμ
    have hG : 0 ≤ Δ - (Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)) := by
      rw [sub_sub_cancel]
      refine Finsupp.le_def.2 fun P => ?_
      have : (ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).coeff P =
          ε * (⌊Δ.coeff P⌋ : ℝ) := by
        rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
          DivisorWithCoeffs.coeff_roundDown, smul_eq_mul]
      have h0 : 0 ≤ ε * (⌊Δ.coeff P⌋ : ℝ) :=
        mul_nonneg hε₀.le (by exact_mod_cast Int.floor_nonneg.2 (hbd P).1)
      rw [Finsupp.coe_zero, Pi.zero_apply]
      exact le_of_le_of_eq h0 this.symm
    have hμ0 := hμ.nonneg hG
    have hpos := hZpos n K E hc (1 + (a - μ)) ⟨a - μ, h1, rfl⟩
    linarith
  · -- the centre meets `X ∖ Z`
    have hEU : E.f E.E.genericPoint ∈ (Z.compl : X.Opens) := by
      by_contra hnot
      refine hc ?_
      rw [E.center_eq_toDivisorOver_center, E.toDivisorOver.center_eq_closure_genericPoint]
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) Z.isClosed
      by_contra hz
      exact hnot hz
    haveI : Nonempty (Z.compl : X.Opens) := ⟨⟨_, hEU⟩⟩
    have hUv : IsNormalVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
      hZlog.isLogPair.isNormalVariety
    haveI : CompactSpace (Z.compl : X.Opens) := by
      haveI : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) := hUv.1
      exact QuasiCompact.compactSpace_of_compactSpace (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX)
    obtain ⟨E', hE'⟩ := Helpers_lem_bcv_model_dlt_lc.exists_isDiscrepancy_restrictOpen hXn
      (Z.compl : X.Opens) hK E hEU hωK hw
    by_contra hneg
    have hneg' : 1 + a ≤ 0 := not_lt.1 hneg
    have hb' : IsLogDiscrepancy (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) n
        (K.restrictOpen (Z.compl : X.Opens))
        ((Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).restrictOpen
          (Z.compl : X.Opens)) E'.valuation (1 + a) := ⟨a, hE', rfl⟩
    have hBS : ∀ P : MMP.Mori.PrimeDivisor (Scheme.Opens.toScheme (Z.compl : X.Opens)),
        ((Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).restrictOpen
          (Z.compl : X.Opens)).coeff P ≠ 0 →
        P ∈ (MMP.Intersection.reducedDivisor (Δ.restrictOpen (Z.compl : X.Opens))).support := by
      intro P hP
      rw [DivisorWithCoeffs.coeff_restrictOpen] at hP
      have hΔP : (Δ.restrictOpen (Z.compl : X.Opens)).coeff P ≠ 0 := by
        rw [DivisorWithCoeffs.coeff_restrictOpen]
        exact coeff_sub_smul_roundDown_ne_zero' (hbd _).1 hP
      rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
        MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf, if_pos]
      · exact one_ne_zero
      · rw [Finsupp.mem_support_iff]
        exact hΔP
    have hB1 : ∀ P ∈ (MMP.Intersection.reducedDivisor
        (Δ.restrictOpen (Z.compl : X.Opens))).support,
        ((Δ - ε • Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).restrictOpen
          (Z.compl : X.Opens)).coeff P ≤ 1 := fun P _ => by
      rw [DivisorWithCoeffs.coeff_restrictOpen]
      exact (hlt _).le
    obtain ⟨P, hP, hPc⟩ := exists_mem_support_center_subset_of_isLogDiscrepancy_lt_one
      (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) hUv.1 hZlog.isSmoothScheme hZlog.isSNCDivisor
      hBS E' hb' (by linarith)
    have h1 := coeff_eq_one_of_isLogDiscrepancy_nonpos
      (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) hUv.1 hZlog.isSmoothScheme hZlog.isSNCDivisor
      hBS hB1 E' hb' hneg' hP hPc
    rw [DivisorWithCoeffs.coeff_restrictOpen] at h1
    exact (hlt _).ne h1

end MMP.BCHM
