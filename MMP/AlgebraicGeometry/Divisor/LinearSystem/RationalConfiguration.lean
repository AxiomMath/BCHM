module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.SupNorm
public import MMP.LinearAlgebra.Matrix.RationalApproximation
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# Rational approximation of a finite configuration of real linear relations

Let `X` be a Noetherian normal scheme, `φ₁, …, φₖ` units of the ring of rational functions
`K(X)`, `L₁, …, Lₑ` integral divisors and `G⁰, …, Gᴺ` `ℝ`-divisors on `X` with
`Gʲ - G⁰ = ∑ᵢ rᵢⱼ div(φᵢ) + ∑ₗ sₗⱼ Lₗ` for `1 ≤ j ≤ N` and real `rᵢⱼ, sₗⱼ`. Given a set `J` of
indices for which `Gʲ` is a `ℚ`-divisor and `ε > 0`, there are `ℚ`-divisors `C⁰, …, Cᴺ` and
rational `xᵢⱼ, yₗⱼ` with `Cʲ = Gʲ` for `j ∈ J`, `‖Cʲ - Gʲ‖ < ε`, `Cʲ` and `Gʲ` having the same
sign at every prime divisor, and `Cʲ - C⁰ = ∑ᵢ xᵢⱼ div(φᵢ) + ∑ₗ yₗⱼ Lₗ` for `1 ≤ j ≤ N`.

The coefficients of all divisors involved at the finitely many prime divisors in their supports,
together with the `rᵢⱼ, sₗⱼ`, form a real solution of a linear system with rational coefficients;
a nearby rational solution with the same sign pattern (`Matrix.exists_rat_mulVec_eq_near`) gives
the `Cʲ` and the `xᵢⱼ, yₗⱼ`.

## Main results

* `Mori.RDivisor.exists_qDivisor_approx_of_sub_eq_sum`: the `Gʲ` are approximated by `ℚ`-divisors
  `Cʲ` satisfying the same relations with rational coefficients.

## Implementation notes

The scheme `X` is a locally Noetherian, quasi-compact normal scheme, the generality in which
`Mori.principalDivisor` is defined; [BCHM] states the result for a normal complex variety. The
divisors `G` and `C` are indexed by `Fin (N + 1)`, and the relations and their coefficients by
`j : Fin N`, the relation for `j` relating `G j.succ` to `G 0`. A `ℚ`-divisor among the `G j` is
given as the image of a `ℚ`-divisor under `Mori.QDivisor.toRDivisor`. Equality of signs at a prime
divisor is equality of `SignType.sign` of the coefficients there, and the norm is
`Mori.DivisorWithCoeffs.supNorm`.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, §3.5.
-/

public section

open AlgebraicGeometry

namespace MMP.Mori.RDivisor

private lemma exists_rat_config {ι : Type*} (S : Finset ι) {k e N : ℕ}
    (a : Fin k → ι → ℤ) (b : Fin e → ι → ℤ) (g : Fin (N + 1) → ι → ℝ)
    (q : Fin (N + 1) → ι → ℚ) (J : Set (Fin (N + 1))) (r : Fin k → Fin N → ℝ)
    (s : Fin e → Fin N → ℝ)
    (hrel : ∀ (j : Fin N), ∀ P ∈ S,
      g j.succ P - g 0 P = ∑ i, r i j * a i P + ∑ l, s l j * b l P)
    (hq : ∀ j ∈ J, ∀ P ∈ S, g j P = q j P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin (N + 1) → ι → ℚ) (x : Fin k → Fin N → ℚ) (y : Fin e → Fin N → ℚ),
      (∀ j ∈ J, ∀ P ∈ S, c j P = q j P) ∧
      (∀ j, ∀ P ∈ S, |(c j P : ℝ) - g j P| < ε ∧ (g j P = 0 → c j P = 0) ∧
        (g j P ≠ 0 → 0 < (c j P : ℝ) * g j P)) ∧
      ∀ j : Fin N, ∀ P ∈ S, c j.succ P - c 0 P = ∑ i, x i j * a i P + ∑ l, y l j * b l P := by
  classical
  let A : Matrix ((Fin N × S) ⊕ (Fin (N + 1) × S))
      ((Fin (N + 1) × S) ⊕ ((Fin k × Fin N) ⊕ (Fin e × Fin N))) ℚ :=
    Matrix.of fun row col => match row, col with
      | .inl (j, P), .inl cp => (if cp = (j.succ, P) then 1 else 0) - (if cp = (0, P) then 1 else 0)
      | .inl (j, P), .inr (.inl ip) => if ip.2 = j then -(a ip.1 P : ℚ) else 0
      | .inl (j, P), .inr (.inr lp) => if lp.2 = j then -(b lp.1 P : ℚ) else 0
      | .inr (j, P), .inl cp => if j ∈ J then (if cp = (j, P) then 1 else 0) else 0
      | .inr _, .inr _ => 0
  let bv : (Fin N × S) ⊕ (Fin (N + 1) × S) → ℚ := fun row => match row with
    | .inl _ => 0
    | .inr (j, P) => if j ∈ J then q j P else 0
  let x0 : (Fin (N + 1) × S) ⊕ ((Fin k × Fin N) ⊕ (Fin e × Fin N)) → ℝ := fun col => match col with
    | .inl (j, P) => g j P
    | .inr (.inl (i, j)) => r i j
    | .inr (.inr (l, j)) => s l j
  have hc : ∀ (p : Prop) [Decidable p] (u v : ℚ),
      (((if p then u else v : ℚ)) : ℝ) = if p then (u : ℝ) else (v : ℝ) :=
    fun p _ u v => by split_ifs <;> rfl
  have hx : Matrix.mulVec (A.map ((↑) : ℚ → ℝ)) x0 = fun i => (bv i : ℝ) := by
    funext row
    rcases row with ⟨j, P⟩ | ⟨j, P⟩
    · have := hrel j P.1 P.2
      simp only [mul_comm (r _ _), mul_comm (s _ _)] at this
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, A, bv, x0,
        sub_mul, Finset.sum_sub_distrib, ite_mul, ite_and, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.sum_neg_distrib]
      simp [hc, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
      linarith
    · by_cases hj : j ∈ J
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, A, bv, x0,
          hj, ite_and, ite_mul]
        simp [hc, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
        exact hq j hj P.1 P.2
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, A, bv, x0,
          hj]
  obtain ⟨y, hy, hy2⟩ := Matrix.exists_rat_mulVec_eq_near A bv x0 hx hε
  refine ⟨fun j P => if h : P ∈ S then y (.inl (j, ⟨P, h⟩)) else 0,
    fun i j => y (.inr (.inl (i, j))), fun l j => y (.inr (.inr (l, j))), ?_, ?_, ?_⟩
  · intro j hj P hP
    have := congrFun hy (.inr (j, ⟨P, hP⟩))
    simp [A, bv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hj,
      ite_and, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq'] at this
    simpa [hP] using this
  · intro j P hP
    simpa [hP] using hy2 (.inl (j, ⟨P, hP⟩))
  · intro j P hP
    have := congrFun hy (.inl (j, ⟨P, hP⟩))
    simp [A, bv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', sub_mul,
      Finset.sum_sub_distrib] at this
    simp only [hP, dite_true]
    simp only [mul_comm (y _)]
    linarith

/-- Rational approximation of a finite configuration of real linear relations: if
`Gʲ - G⁰ = ∑ᵢ rᵢⱼ div(φᵢ) + ∑ₗ sₗⱼ Lₗ` for `1 ≤ j ≤ N` and `Gʲ` is a `ℚ`-divisor for `j ∈ J`,
then for every `ε > 0` there are `ℚ`-divisors `Cʲ` and rational `xᵢⱼ, yₗⱼ` with `Cʲ = Gʲ` for
`j ∈ J`, `‖Cʲ - Gʲ‖ < ε`, the same sign as `Gʲ` at every prime divisor, and
`Cʲ - C⁰ = ∑ᵢ xᵢⱼ div(φᵢ) + ∑ₗ yₗⱼ Lₗ`. -/
@[mmp "lem_bpr_rational_configuration"]
public theorem exists_qDivisor_approx_of_sub_eq_sum
    {X : Scheme} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {k e N : ℕ} (φ : Fin k → (RationalFunctions X)ˣ) (L : Fin e → Divisor X)
    (G : Fin (N + 1) → RDivisor X) (r : Fin k → Fin N → ℝ) (s : Fin e → Fin N → ℝ)
    (hG : ∀ j : Fin N, G j.succ - G 0 =
      ∑ i, r i j • Divisor.toRDivisor (principalDivisor (φ i)) +
        ∑ l, s l j • Divisor.toRDivisor (L l))
    (J : Set (Fin (N + 1))) (hJ : ∀ j ∈ J, ∃ Q : QDivisor X, QDivisor.toRDivisor Q = G j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : Fin (N + 1) → QDivisor X) (x : Fin k → Fin N → ℚ) (y : Fin e → Fin N → ℚ),
      (∀ j ∈ J, QDivisor.toRDivisor (C j) = G j) ∧
      (∀ j, DivisorWithCoeffs.supNorm (QDivisor.toRDivisor (C j) - G j) < ε ∧
        ∀ P, SignType.sign ((C j).coeff P) = SignType.sign ((G j).coeff P)) ∧
      ∀ j : Fin N, C j.succ - C 0 =
        ∑ i, x i j • Divisor.toQDivisor (principalDivisor (φ i)) +
          ∑ l, y l j • Divisor.toQDivisor (L l) := by
  classical
  choose! Q hQ using hJ
  let S : Finset (MMP.Mori.PrimeDivisor X) :=
    ((Finset.univ.biUnion fun j => (G j).support) ∪
      (Finset.univ.biUnion fun i => (principalDivisor (φ i)).support)) ∪
      (Finset.univ.biUnion fun l => (L l).support)
  have hGS : ∀ j P, P ∉ S → G j P = 0 := fun j P hP => by
    by_contra h
    exact hP (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)))
  have hPS : ∀ i P, P ∉ S → principalDivisor (φ i) P = 0 := fun i P hP => by
    by_contra h
    exact hP (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)))
  have hLS : ∀ l P, P ∉ S → L l P = 0 := fun l P hP => by
    by_contra h
    exact hP (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have hrel : ∀ j : Fin N, ∀ P ∈ S, (G j.succ P : ℝ) - G 0 P =
      ∑ i, r i j * ((principalDivisor (φ i) P : ℤ) : ℝ) + ∑ l, s l j * ((L l P : ℤ) : ℝ) := by
    intro j P _
    have := congrArg (fun D : RDivisor X => D P) (hG j)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, Pi.add_apply, smul_eq_mul] at this
    rw [sub_eq_iff_eq_add'] at this ⊢
    exact this
  have hq : ∀ j ∈ J, ∀ P ∈ S, G j P = ((Q j P : ℚ) : ℝ) := by
    intro j hj P _
    have := congrArg (fun D : RDivisor X => D P) (hQ j hj)
    exact this.symm
  obtain ⟨c, x, y, h1, h2, h3⟩ := exists_rat_config S
    (fun i P => principalDivisor (φ i) P) (fun l P => L l P) (fun j P => G j P)
    (fun j P => Q j P) J r s hrel hq hε
  let C : Fin (N + 1) → QDivisor X := fun j =>
    Finsupp.onFinset S (fun P => if P ∈ S then c j P else 0) (by
      intro P hP
      by_contra h
      exact hP (by simp [h]))
  have hC : ∀ j P, (C j) P = if P ∈ S then c j P else 0 := fun j P => rfl
  refine ⟨C, x, y, ?_, ?_, ?_⟩
  · intro j hj
    refine Finsupp.ext fun P => ?_
    by_cases hP : P ∈ S
    · have h := hq j hj P hP
      show (((C j) P : ℚ) : ℝ) = G j P
      rw [hC, if_pos hP, h1 j hj P hP, h]
    · show (((C j) P : ℚ) : ℝ) = G j P
      rw [hC, if_neg hP, hGS j P hP]
      simp
  · intro j
    have hnorm : ∀ P, ‖(QDivisor.toRDivisor (C j) - G j).coeff P‖₊ < ε.toNNReal := by
      intro P
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.coe_toNNReal _ hε.le, Real.norm_eq_abs]
      by_cases hP : P ∈ S
      · have := (h2 j P hP).1
        show |(((C j) P : ℚ) : ℝ) - G j P| < ε
        rwa [hC, if_pos hP]
      · show |(((C j) P : ℚ) : ℝ) - G j P| < ε
        rw [hC, if_neg hP, hGS j P hP]
        simpa using hε
    refine ⟨?_, fun P => ?_⟩
    · unfold DivisorWithCoeffs.supNorm
      have : (((QDivisor.toRDivisor (C j) - G j).support.sup
          fun P => ‖(QDivisor.toRDivisor (C j) - G j).coeff P‖₊ : NNReal) : ℝ) <
          (ε.toNNReal : ℝ) := by
        rw [NNReal.coe_lt_coe]
        exact (Finset.sup_lt_iff (by simpa using hε)).2 fun P _ => hnorm P
      rwa [Real.coe_toNNReal _ hε.le] at this
    · by_cases hP : P ∈ S
      · have h := h2 j P hP
        show SignType.sign ((C j) P) = SignType.sign (G j P)
        rw [hC, if_pos hP]
        rcases lt_trichotomy (G j P) 0 with hlt | heq | hgt
        · have : 0 < (c j P : ℝ) * G j P := h.2.2 hlt.ne
          have hc0 : c j P < 0 := by
            have : (c j P : ℝ) < 0 := by nlinarith
            exact_mod_cast this
          rw [sign_neg hc0, sign_neg hlt]
        · rw [h.2.1 heq, heq]; simp
        · have : 0 < (c j P : ℝ) * G j P := h.2.2 hgt.ne'
          have hc0 : 0 < c j P := by
            have : (0 : ℝ) < c j P := by nlinarith
            exact_mod_cast this
          rw [sign_pos hc0, sign_pos hgt]
      · show SignType.sign ((C j) P) = SignType.sign (G j P)
        rw [hC, if_neg hP, hGS j P hP]
        simp
  · intro j
    refine Finsupp.ext fun P => ?_
    by_cases hP : P ∈ S
    · have h := h3 j P hP
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, Pi.add_apply, smul_eq_mul, hC, if_pos hP]
      exact h
    · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, Pi.add_apply, smul_eq_mul, hC, if_neg hP]
      have h0 : ∀ i, (Divisor.toQDivisor (principalDivisor (φ i))) P = 0 := fun i => by
        show (((principalDivisor (φ i) P : ℤ)) : ℚ) = 0
        rw [hPS i P hP]; rfl
      have h0' : ∀ l, (Divisor.toQDivisor (L l)) P = 0 := fun l => by
        show (((L l P : ℤ)) : ℚ) = 0
        rw [hLS l P hP]; rfl
      simp [h0, h0']

end MMP.Mori.RDivisor

end
