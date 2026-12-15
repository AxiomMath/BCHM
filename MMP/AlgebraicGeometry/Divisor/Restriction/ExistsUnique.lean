module

public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.LinearAlgebra.Matrix.RationalApproximation
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Existence and uniqueness of the restriction of an `ℝ`-Cartier divisor

Let `X` be a Noetherian integral normal scheme, `P` a prime divisor of `X`, and `j : S ⟶ X` a
closed immersion of an integral normal scheme with image `P`. If `D` is an `ℝ`-Cartier divisor
on `X` whose coefficient along `P` is zero, then `D` has exactly one restriction to `S` in the
sense of `RDivisor.IsRestriction`.

Existence: writing `D = ∑ rᵢ Lᵢ` with `Lᵢ` Cartier and choosing a uniformizer `t` of `𝒪_{X,P}`,
the Cartier divisors `Lᵢ - (coeff_P Lᵢ) div(t)` have coefficient zero along `P` and still sum to
`D` with the coefficients `rᵢ`. Uniqueness: the difference of two candidate restrictions is the
image of a real solution of an integral linear system; approximating it by rational solutions
reduces the claim to the fact that the pull-back of a Cartier divisor that is zero as a Weil
divisor vanishes, its local equations being units by algebraic Hartogs.

## Main results

* `RDivisor.existsUnique_isRestriction`: `D` has a unique restriction to `S`.

## Implementation notes

In [BCHM] `X` is a normal complex variety. The argument uses only that `X` is a Noetherian
integral normal scheme, so the result is stated in that generality, and `S` is the source of a
closed immersion `j` with `Set.range j = P`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

/-- A common denominator for finitely many rational numbers. -/
private theorem exists_common_den {ι : Type*} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ l, ∃ m : ℤ, (N : ℚ) * y l = m := by
  classical
  refine ⟨∏ l, (y l).den, Finset.prod_pos fun l _ => (y l).den_pos, fun l => ?_⟩
  obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun l => (y l).den) (Finset.mem_univ l)
  refine ⟨M * (y l).num, ?_⟩
  rw [hM]
  push_cast
  rw [mul_assoc, ← Rat.den_mul_eq_num]
  push_cast
  ring

/-- If an integral linear form `d` vanishes on the integral solutions of an integral linear system
`c`, then it vanishes on its real solutions (approximation by rational solutions). -/
private theorem real_of_int {ι κ : Type*} [Fintype ι] [Fintype κ] (c : κ → ι → ℤ) (d : ι → ℤ)
    (h : ∀ n : ι → ℤ, (∀ k, ∑ l, n l * c k l = 0) → ∑ l, n l * d l = 0)
    (z : ι → ℝ) (hz : ∀ k, ∑ l, z l * (c k l : ℝ) = 0) : ∑ l, z l * (d l : ℝ) = 0 := by
  by_contra hne
  set c0 : ℝ := ∑ l, z l * (d l : ℝ) with hc0
  have hpos : 0 < |c0| := abs_pos.mpr hne
  set Sd : ℝ := ∑ l, |(d l : ℝ)| with hSd
  have hSd0 : 0 ≤ Sd := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hε : 0 < |c0| / (Sd + 1) := by positivity
  obtain ⟨y, hy, hyz⟩ := Matrix.exists_rat_mulVec_eq_near
    (Matrix.of fun k l => (c k l : ℚ)) (fun _ => (0 : ℚ)) z (by
      funext k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      simpa [mul_comm] using hz k) hε
  obtain ⟨N, hN, hNy⟩ := exists_common_den y
  choose m hm using hNy
  have h1 : ∑ l, m l * d l = 0 := by
    refine h m fun k => ?_
    have := congrFun hy k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have h2 : ((∑ l, m l * c k l : ℤ) : ℚ) = (N : ℚ) * ∑ l, c k l * y l := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hm l]; ring
    rw [this, mul_zero] at h2
    exact_mod_cast h2
  have h3 : ∑ l, (d l : ℚ) * y l = 0 := by
    have h2 : ((∑ l, m l * d l : ℤ) : ℚ) = (N : ℚ) * ∑ l, d l * y l := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hm l]; ring
    rw [h1] at h2
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa [hN'] using h2.symm
  have h4 : ∑ l, (y l : ℝ) * (d l : ℝ) = 0 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h3
    simpa [mul_comm] using this
  have h5 : c0 = ∑ l, (z l - y l) * (d l : ℝ) := by
    simp only [sub_mul, Finset.sum_sub_distrib, h4, sub_zero, hc0]
  have h6 : |∑ l, (z l - y l) * (d l : ℝ)| ≤ ∑ l, (|c0| / (Sd + 1)) * |(d l : ℝ)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_sub_comm]
    exact (hyz l).1.le
  rw [← h5, ← Finset.mul_sum] at h6
  have : |c0| / (Sd + 1) * Sd < |c0| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

variable {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S]
  [IsNormal S]

/-- The coefficient of a real combination of divisors. -/
private theorem coeff_sum_smul_toRDivisor {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (N : ι → Divisor X) (E : PrimeDivisor X) :
    (∑ l ∈ s, z l • Divisor.toRDivisor (N l)).coeff E = ∑ l ∈ s, z l * ((N l).coeff E : ℝ) := by
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, smul_eq_mul]

/-- The coefficient of an integral combination of divisors. -/
private theorem coeff_sum_zsmul {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (N : ι → Divisor X) (E : PrimeDivisor X) :
    (∑ l ∈ s, n l • N l).coeff E = ∑ l ∈ s, n l * (N l).coeff E := by
  change (∑ l ∈ s, n l • N l) E = _
  rw [Finsupp.finset_sum_apply]
  simp [DivisorWithCoeffs.coeff]

variable (j : S ⟶ X)

private theorem hgen_add {A B : Divisor X}
    (hA : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ A.supp)
    (hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ B.supp) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ (A + B).supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  rw [DivisorWithCoeffs.coeff_add] at hE
  by_cases h : A.coeff E = 0
  · rw [h, zero_add] at hE
    exact hB Z (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hE, hx⟩)
  · exact hA Z (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, h, hx⟩)

private theorem hgen_zsmul {A : Divisor X} (n : ℤ)
    (hA : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ A.supp) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ (n • A).supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  rw [DivisorWithCoeffs.coeff_smul] at hE
  refine hA Z (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, fun h => hE ?_, hx⟩)
  rw [h, smul_zero]

private theorem hgen_zero :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ (0 : Divisor X).supp :=
  fun Z h => by
    obtain ⟨E, hE, -⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
    exact hE (DivisorWithCoeffs.coeff_zero E)

/-- Pull-backs of integral combinations of Cartier divisors. -/
private theorem exists_isPullback_sum {ι : Type*} (n : ι → ℤ) (N : ι → Divisor X)
    (hN : ∀ l, (N l).IsCartier) (N' : ι → Divisor S)
    (hpb : ∀ l, ∃ hB : ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (N l).supp, (N l).IsPullback j hB (N' l))
    (s : Finset ι) :
    ∃ hB : ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (∑ l ∈ s, n l • N l).supp,
      (∑ l ∈ s, n l • N l).IsPullback j hB (∑ l ∈ s, n l • N' l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨hgen_zero j, Divisor.isPullback_zero _⟩
  | insert a s ha ih =>
    obtain ⟨hBs, hs⟩ := ih
    obtain ⟨hBa, ha'⟩ := hpb a
    have hBa' := hgen_zsmul j (n a) hBa
    have h1 := ha'.zsmul (hN a) (n a) hBa'
    have hcs : (∑ l ∈ s, n l • N l).IsCartier :=
      AddSubgroup.sum_mem Divisor.cartierSubgroup fun l _ => (hN l).zsmul (n l)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hgen_add j hBa' hBs,
      h1.add ((hN a).zsmul (n a)) hcs (hgen_add j hBa' hBs) hs⟩

/-- Integral linear relations among Cartier divisors are preserved by pull-back. -/
private theorem sum_zsmul_eq_zero_of_isPullback {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (N : ι → Divisor X) (hN : ∀ l, (N l).IsCartier) (N' : ι → Divisor S)
    (hpb : ∀ l, ∃ hB : ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (N l).supp, (N l).IsPullback j hB (N' l))
    (h0 : ∑ l, n l • N l = 0) : ∑ l, n l • N' l = 0 := by
  obtain ⟨hB, hp⟩ := exists_isPullback_sum j n N hN N' hpb Finset.univ
  have hp0 : (0 : Divisor X).IsPullback j (hgen_zero j) (∑ l, n l • N' l) := hp.of_eq h0
  exact hp0.eq Divisor.isCartier_zero (Divisor.isPullback_zero (hgen_zero j))

/-- Real linear relations among Cartier divisors are preserved by pull-back. -/
private theorem sum_smul_toRDivisor_eq_zero {ι : Type*} [Fintype ι] (N : ι → Divisor X)
    (hN : ∀ l, (N l).IsCartier) (N' : ι → Divisor S)
    (hpb : ∀ l, ∃ hB : ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (N l).supp, (N l).IsPullback j hB (N' l))
    (z : ι → ℝ) (hz : ∑ l, z l • Divisor.toRDivisor (N l) = 0) :
    ∑ l, z l • Divisor.toRDivisor (N' l) = 0 := by
  classical
  ext Q
  rw [coeff_sum_smul_toRDivisor, DivisorWithCoeffs.coeff_zero]
  let T : Finset (PrimeDivisor X) := Finset.univ.biUnion fun l => (N l).support
  refine real_of_int (κ := T) (fun k l => (N l).coeff k.1) (fun l => (N' l).coeff Q) ?_ z ?_
  · intro n hn
    have h0 : ∑ l, n l • N l = 0 := by
      ext E
      rw [coeff_sum_zsmul, DivisorWithCoeffs.coeff_zero]
      by_cases hE : E ∈ T
      · exact hn ⟨E, hE⟩
      · refine Finset.sum_eq_zero fun l _ => ?_
        have : (N l).coeff E = 0 := by
          by_contra hne
          exact hE (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
        rw [this, mul_zero]
    have h1 := sum_zsmul_eq_zero_of_isPullback j n N hN N' hpb h0
    have h2 := congrArg (fun G : Divisor S => G.coeff Q) h1
    simpa [coeff_sum_zsmul] using h2
  · intro k
    have h2 := congrArg (fun G : RDivisor X => G.coeff k.1) hz
    simpa [coeff_sum_smul_toRDivisor] using h2

/-- The generic point of `S` is mapped to the generic point of `P`. -/
private theorem map_componentGenericPoint_eq [IsIntegral S] (P : PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (Z : irreducibleComponents S) :
    j (componentGenericPoint S Z) = P.genericPoint := by
  have hZ : (Z : Set S) = Set.univ := by
    have h : ∀ T ∈ irreducibleComponents S, T = Set.univ := by
      rw [irreducibleComponents_eq_singleton]; exact fun T hT => hT
    exact h _ Z.2
  have hgen : IsGenericPoint (componentGenericPoint S Z) (Set.univ : Set S) :=
    hZ ▸ isGenericPoint_componentGenericPoint S Z
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (componentGenericPoint S Z) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes (hgen.specializes (Set.mem_univ s))
  have h2 : j (componentGenericPoint S Z) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- A divisor with coefficient zero along `P` does not contain the image of the generic point of
`S` in its support. -/
private theorem notMem_supp_of_coeff_eq_zero [IsIntegral S] (P : PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (L : Divisor X) (hL : L.coeff P = 0) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ L.supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  rw [map_componentGenericPoint_eq j P hP Z, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at hx
  obtain rfl := MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx
  exact hE hL

end Aux

/-- Let `X` be a Noetherian integral normal scheme, `P` a prime divisor of `X` and `j : S ⟶ X`
a closed immersion of an integral normal scheme with image `P`. An `ℝ`-Cartier divisor `D` on
`X` whose coefficient along `P` is zero has exactly one restriction to `S` in the sense of
`RDivisor.IsRestriction`. -/
@[mmp "lem_bpr_restriction_exists_unique"]
public theorem RDivisor.existsUnique_isRestriction {X S : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) [IsClosedImmersion j]
    (P : PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X))
    (D : RDivisor X) (hD : Flips.IsCartierCombination D) (hDP : D.coeff P = 0) :
    ∃! G : RDivisor S, D.IsRestriction j P G := by
  classical
  haveI : CompactSpace S := j.isClosedEmbedding.compactSpace
  obtain ⟨m, r, L, hLc, hDr⟩ := hD
  replace hDr : D = ∑ i, r i • Divisor.toRDivisor (L i) := hDr
  obtain ⟨t, ht⟩ := MMP.Positivity.PrimeDivisor.exists_ord_eq_one (X := X) P
  set L₁ : Fin m → Divisor X := fun i => L i - (L i).coeff P • principalDivisor t with hL₁
  have hL₁c : ∀ i, (L₁ i).IsCartier := fun i =>
    (hLc i).sub ((Divisor.isCartier_principalDivisor t).zsmul _)
  have hL₁P : ∀ i, (L₁ i).coeff P = 0 := fun i => by
    simp [hL₁, coeff_principalDivisor, ht]
  have hDP' : ∑ i, r i * ((L i).coeff P : ℝ) = 0 := by
    have := congrArg (fun G : RDivisor X => G.coeff P) hDr
    simpa [coeff_sum_smul_toRDivisor, hDP] using this.symm
  have hDL₁ : D = ∑ i, r i • Divisor.toRDivisor (L₁ i) := by
    ext E
    rw [hDr]
    simp only [coeff_sum_smul_toRDivisor, hL₁]
    have h1 : ∀ i, ((L i - (L i).coeff P • principalDivisor t).coeff E : ℝ) =
        ((L i).coeff E : ℝ) - ((L i).coeff P : ℝ) * (E.ord t : ℝ) := fun i => by
      simp [coeff_principalDivisor]
    simp only [h1, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, r i * (((L i).coeff P : ℝ) * (E.ord t : ℝ)) = 0 := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hDP', zero_mul]
    rw [this, sub_zero]
  have hgen : ∀ i (Z : irreducibleComponents S), j (componentGenericPoint S Z) ∉ (L₁ i).supp :=
    fun i => notMem_supp_of_coeff_eq_zero j P hP (L₁ i) (hL₁P i)
  choose L₂ hL₂ using fun i => (hL₁c i).exists_isPullback (f := j) (hgen i)
  have hpb : ∀ i, ∃ hB : ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (L₁ i).supp, (L₁ i).IsPullback j hB (L₂ i) :=
    fun i => ⟨hgen i, hL₂ i⟩
  refine ⟨∑ i, r i • Divisor.toRDivisor (L₂ i),
    ⟨m, r, L₁, L₂, hL₁c, hL₁P, hDL₁, hpb, rfl⟩, ?_⟩
  rintro G ⟨m', r', K, K', hKc, -, hDK, hKpb, rfl⟩
  have hz : ∑ l : Fin m ⊕ Fin m', Sum.elim r (fun i => - r' i) l •
      Divisor.toRDivisor (Sum.elim L₁ K l) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [← hDL₁, ← hDK]
    exact add_neg_cancel D
  have key := sum_smul_toRDivisor_eq_zero j (Sum.elim L₁ K)
    (fun l => by rcases l with l | l; exacts [hL₁c l, hKc l]) (Sum.elim L₂ K')
    (fun l => by rcases l with l | l; exacts [hpb l, hKpb l]) _ hz
  rw [Fintype.sum_sum_type] at key
  simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib] at key
  exact (add_neg_eq_zero.mp key).symm

end MMP.Mori
