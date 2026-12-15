module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraIntegralClosure

/-!
# The sections of weight `e` of `K^{1/d}` form a quasi-coherent ideal sheaf

Let `X` be a scheme, `K ⊆ 𝒪_X` a quasi-coherent ideal sheaf and `d ≥ 1`. For an affine open
`U = Spec R ⊆ X` and `e ∈ ℤ` put `S_e(U) = {g ∈ R | g^d ∈ \overline{K^e(U)}}`. Since integral
closure of ideals commutes with localization [SwansonHuneke2006], `S_e(D(f)) = S_e(U) R_f` for
every `f ∈ R`, so the sets `S_e(U)` are the sections over affine opens of a quasi-coherent ideal
sheaf `J_e(K, d)` of `𝒪_X`. The Rees algebra `A(K^{1/d}) = ⨁_e J_e(K, d) s^{-e}` is then a
quasi-coherent graded `𝒪_X`-subalgebra of `𝒪_X[s, s⁻¹]`.

## Main results

* `coe_weightedSectionIdeal_ideal_and_exists_subalgebra`: for `0 < d`, the sections of
  `weightedSectionIdeal K d e` over every affine open `U` are exactly the `g` with `g^d` integral
  over `K^e(U)`, and each `weightedReesAlgebra K d U` is a `Γ(X, U)`-subalgebra of
  `Γ(X, U)[T;T⁻¹]`.

## Implementation notes

* `weightedSectionIdeal K d e` is by construction an `AlgebraicGeometry.Scheme.IdealSheafData`,
  i.e. a quasi-coherent ideal sheaf whose ideals over affine opens are compatible with localization
  at basic opens. `coe_weightedSectionIdeal_ideal_and_exists_subalgebra` identifies its sections
  over each affine open `U` with `S_e(U)`, and `S_e(D(f)) = S_e(U) R_f` is then
  `AlgebraicGeometry.Scheme.IdealSheafData.map_ideal_basicOpen`.
* The sections of `weightedReesAlgebra K d` over affine opens are given coefficientwise by the
  sections of the `J_e`, so `A(K^{1/d})` is graded and compatible with localization because the
  `J_e` are. That each `A(K^{1/d})(U)` is closed under multiplication and contains `1` is stated as
  the existence of a `Γ(X, U)`-subalgebra with the same underlying submodule.
* The hypothesis `0 < d` is needed: for `d = 0` and `e ≥ 1` the set `S_e(U)` is empty whenever
  `K(U) ≠ R`, and it can become all of `R_f` after localization. Noetherianity, coherence of `K`
  and a base field are not needed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][Wlodarczyk2023]
* [I. Swanson, C. Huneke, *Integral closure of ideals, rings, and modules*][SwansonHuneke2006]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ReesAux

variable {R : Type*} [CommRing R]

/-- The generators of the algebra `R[s, I s^{-d}]`. -/
private noncomputable abbrev reesGen (I : Ideal R) (d : ℕ) : Set R[T;T⁻¹] :=
  insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (I : Set R))

/-- The algebra `R[s, I s^{-d}] ⊆ R[s, s⁻¹]`. -/
private noncomputable abbrev reesAlg (I : Ideal R) (d : ℕ) : Subalgebra R R[T;T⁻¹] :=
  Algebra.adjoin R (reesGen I d)

/-- `x` satisfies an equation of integral dependence over the ideal `J`. -/
private def IsIntDep (J : Ideal R) (x : R) : Prop :=
  ∃ p : Polynomial R, p.Monic ∧ p.eval x = 0 ∧ ∀ i, p.coeff i ∈ J ^ (p.natDegree - i)

private lemma coeff_C_mul_T' (a : R) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private lemma coeff_add' (f g : R[T;T⁻¹]) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma coeff_mul_C_mul_T (a : R) (n m : ℤ) (f : R[T;T⁻¹]) :
    (f * (C a * T n)).coeff m = f.coeff (m - n) * a := by
  rw [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := m - n) (by intro m' _; omega)

private lemma mem_reesAlg_of_mem_pow (I : Ideal R) (d : ℕ) :
    ∀ (k : ℕ) (a : R), a ∈ I ^ k →
      C a * T (-((d * k : ℕ) : ℤ)) ∈ reesAlg I d := by
  intro k
  induction k with
  | zero =>
    intro a _
    simpa using Subalgebra.algebraMap_mem (reesAlg I d) a
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · have h1 := ih m hm
      have h2 : C n * T (-(d : ℤ)) ∈ reesAlg I d :=
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)
      have := mul_mem h1 h2
      convert this using 1
      rw [map_mul, mul_mul_mul_comm, ← T_add]
      congr 2
      push_cast
      ring
    · simpa [map_add, add_mul] using add_mem hx hy

/-- The least `j` with `-n ≤ d * j`: the smallest power of `I` that contains the coefficient of
`s^n` in `R[s, I s^{-d}]`. -/
private def wt (d : ℕ) (n : ℤ) : ℕ := ((-n).toNat + (d - 1)) / d

private lemma wt_add_le {d : ℕ} (hd : 0 < d) (a b : ℤ) : wt d (a + b) ≤ wt d a + wt d b := by
  unfold wt
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set x := (-a).toNat
  set y := (-b).toNat
  have hz : (-(a + b)).toNat ≤ x + y := by omega
  have hx : x + d < ((x + d) / (d + 1) + 1) * (d + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have hy : y + d < ((y + d) / (d + 1) + 1) * (d + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have : (-(a + b)).toNat + d < ((x + d) / (d + 1) + (y + d) / (d + 1) + 1) * (d + 1) := by
    nlinarith
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)).2 this
  omega

private lemma wt_of_nonneg {d : ℕ} (hd : 0 < d) {n : ℤ} (hn : 0 ≤ n) : wt d n = 0 := by
  unfold wt
  rw [Nat.div_eq_of_lt] <;> omega

private lemma wt_neg_mul {d : ℕ} (hd : 0 < d) (k : ℕ) : wt d (-((d * k : ℕ) : ℤ)) = k := by
  unfold wt
  rw [neg_neg, Int.toNat_natCast, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
  simp

private lemma coeff_mem_pow_wt {I : Ideal R} {d : ℕ} (hd : 0 < d) {s : R[T;T⁻¹]}
    (hs : s ∈ reesAlg I d) (n : ℤ) : s.coeff n ∈ I ^ wt d n := by
  induction hs using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · have : (T 1 : R[T;T⁻¹]) = C 1 * T 1 := by simp
      rw [this, coeff_C_mul_T']
      split_ifs with h
      · subst h
        rw [wt_of_nonneg hd (by norm_num)]
        simp
      · exact zero_mem _
    · rw [coeff_C_mul_T']
      split_ifs with h
      · subst h
        have := wt_neg_mul hd 1
        simp only [mul_one] at this
        rw [this]
        simpa using hk
      · exact zero_mem _
  | algebraMap r =>
    have : algebraMap R R[T;T⁻¹] r = C r * T 0 := by rw [T_zero, mul_one]; rfl
    rw [this, coeff_C_mul_T']
    split_ifs with h
    · subst h
      rw [wt_of_nonneg hd le_rfl]
      simp
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [coeff_add']
    exact add_mem (hx n) (hy n)
  | mul x y _ _ hx hy =>
    show (x * y).coeff n ∈ _
    rw [AddMonoidAlgebra.mul_apply]
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    dsimp only
    split_ifs with h
    · subst h
      have h1 := Ideal.mul_mem_mul (hx a) (hy b)
      rw [← pow_add] at h1
      exact Ideal.pow_le_pow_right (wt_add_le hd a b) h1
    · exact zero_mem _

/-- The polynomial `X^m + ∑_{i<m} c_i X^i` is monic of degree `m` with coefficient `c_i` at `X^i`
for `i < m`. -/
private lemma exists_monic_natDegree_eq {A : Type*} [CommRing A] [Nontrivial A] (m : ℕ)
    (c : ℕ → A) :
    ∃ q : Polynomial A, q.Monic ∧ q.natDegree = m ∧ (∀ i < m, q.coeff i = c i) ∧
      ∀ x : A, q.eval x = x ^ m + ∑ i ∈ Finset.range m, c i * x ^ i := by
  have hdeg : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) :
      Polynomial A).degree < m := Polynomial.degree_sum_fin_lt _
  refine ⟨Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add hdeg, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hdeg)]
    simp
  · intro i hi
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hi.ne, zero_add,
      Polynomial.finset_sum_coeff]
    simp [Polynomial.coeff_C_mul_X_pow,
      Fin.sum_univ_eq_sum_range (fun j => if i = j then c j else 0) m, Finset.sum_ite_eq, hi]
  · intro x
    simp [Polynomial.eval_finset_sum, Fin.sum_univ_eq_sum_range (fun i => c i * x ^ i)]

/-- The coefficient of `s^n` as an additive map. -/
private noncomputable def cf (n : ℤ) : R[T;T⁻¹] →+ R :=
  AddMonoidHom.mk' (fun f => f.coeff n) (fun f g => coeff_add' f g n)

private lemma cf_apply (n : ℤ) (f : R[T;T⁻¹]) : cf n f = f.coeff n := rfl

private lemma isIntDep_of_isIntegral {I : Ideal R} {d : ℕ} (hd : 0 < d) (e : ℕ) (g : R)
    (h : IsIntegral (reesAlg I d) (C g * T (-(e : ℤ)))) : IsIntDep (I ^ e) (g ^ d) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨0, ?_, by simp, by simp⟩
    simp [Polynomial.Monic, Subsingleton.elim (0 : R) 1]
  have hy : IsIntegral (reesAlg I d) (C (g ^ d) * T (-((d * e : ℕ) : ℤ))) := by
    have := h.pow d
    convert this using 1
    rw [mul_pow, ← map_pow, T_pow]
    congr 2
    push_cast
    ring
  obtain ⟨P, hPm, hP⟩ := hy
  set m := P.natDegree with hm
  set c : ℕ → R := fun i => ((P.coeff i : reesAlg I d) : R[T;T⁻¹]).coeff
    (-((d * (e * (m - i)) : ℕ) : ℤ)) with hc
  have hsum : ∑ i ∈ Finset.range (m + 1), c i * (g ^ d) ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hP
    have := congrArg (cf (-((d * (e * m) : ℕ) : ℤ))) hP
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_pow, ← map_pow, T_pow, cf_apply]
    change _ = (((P.coeff i : reesAlg I d) : R[T;T⁻¹]) * _).coeff _
    rw [coeff_mul_C_mul_T]
    have hN : (-((d * (e * m) : ℕ) : ℤ)) - (↑i * -((d * e : ℕ) : ℤ)) =
        -((d * (e * (m - i)) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi']
      ring
    rw [hN]
  have hcm : c m = 1 := by
    simp only [hc, Nat.sub_self, mul_zero, Nat.cast_zero, neg_zero]
    have : P.coeff m = 1 := hPm.coeff_natDegree
    rw [this]
    simp
  have hcmem : ∀ i, c i ∈ (I ^ e) ^ (m - i) := by
    intro i
    have := coeff_mem_pow_wt hd (P.coeff i).2 (-((d * (e * (m - i)) : ℕ) : ℤ))
    rwa [wt_neg_mul hd, pow_mul] at this
  obtain ⟨q, hqm, hqd, hqc, hqe⟩ := exists_monic_natDegree_eq m c
  refine ⟨q, hqm, ?_, ?_⟩
  · rw [hqe, ← hsum, Finset.sum_range_succ, hcm, one_mul, add_comm]
  · intro i
    rw [hqd]
    rcases lt_trichotomy i m with hi | hi | hi
    · rw [hqc i hi]
      exact hcmem i
    · subst hi
      have : q.coeff q.natDegree = 1 := hqm.coeff_natDegree
      rw [hqd] at this
      rw [this]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _

private lemma isIntegral_of_isIntDep {I : Ideal R} {d : ℕ} (hd : 0 < d) (e : ℕ) (g : R)
    (h : IsIntDep (I ^ e) (g ^ d)) : IsIntegral (reesAlg I d) (C g * T (-(e : ℤ))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (C g * T (-(e : ℤ))) 0]
    exact isIntegral_zero
  have hy : IsIntegral (reesAlg I d) (C (g ^ d) * T (-((d * e : ℕ) : ℤ))) := by
    obtain ⟨p, hpm, hpe, hpc⟩ := h
    set n := p.natDegree with hn
    have hmem : ∀ i, C (p.coeff i) * T (-((d * (e * (n - i)) : ℕ) : ℤ)) ∈ reesAlg I d :=
      fun i => mem_reesAlg_of_mem_pow I d _ _ (by rw [pow_mul]; exact hpc i)
    set σ : ℕ → reesAlg I d := fun i =>
      ⟨C (p.coeff i) * T (-((d * (e * (n - i)) : ℕ) : ℤ)), hmem i⟩ with hσ
    obtain ⟨Q, hQm, hQd, hQc, -⟩ := exists_monic_natDegree_eq n σ
    have hpn : p.coeff n = 1 := hpm.coeff_natDegree
    have hQn : Q.coeff n = σ n := by
      have : Q.coeff Q.natDegree = 1 := hQm.coeff_natDegree
      rw [hQd] at this
      rw [this]
      apply Subtype.ext
      simp [hσ, hpn]
    have hQi : ∀ i ≤ n, Q.coeff i = σ i := by
      intro i hi
      rcases hi.lt_or_eq with hi | rfl
      · exact hQc i hi
      · exact hQn
    refine ⟨Q, hQm, ?_⟩
    rw [Polynomial.eval₂_eq_sum_range, hQd]
    have key : ∀ i ∈ Finset.range (n + 1),
        algebraMap (reesAlg I d) R[T;T⁻¹] (Q.coeff i) * (C (g ^ d) * T (-((d * e : ℕ) : ℤ))) ^ i =
        C (p.coeff i * (g ^ d) ^ i) * T (-((d * (e * n) : ℕ) : ℤ)) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hQi i hi', mul_pow, ← map_pow, T_pow]
      change (C (p.coeff i) * T (-((d * (e * (n - i)) : ℕ) : ℤ))) *
        (C ((g ^ d) ^ i) * T _) = _
      rw [mul_mul_mul_comm, ← map_mul, ← T_add]
      congr 2
      push_cast [Nat.cast_sub hi']
      ring
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← map_sum]
    have : ∑ i ∈ Finset.range (n + 1), p.coeff i * (g ^ d) ^ i = 0 := by
      rw [← hpe, Polynomial.eval_eq_sum_range]
    rw [this]
    simp
  refine IsIntegral.of_pow hd ?_
  rw [mul_pow, ← map_pow, T_pow]
  convert hy using 3
  push_cast
  ring

private lemma isIntegral_of_mem_subalgebra (S : Subalgebra R R[T;T⁻¹]) {x : R[T;T⁻¹]}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (A := R[T;T⁻¹]) (x := (⟨x, hx⟩ : S))

private lemma isIntDep_top (J : Ideal R) (hJ : J = ⊤) (x : R) : IsIntDep J x := by
  refine ⟨Polynomial.X - Polynomial.C x, Polynomial.monic_X_sub_C x, by simp, fun i => ?_⟩
  subst hJ
  rw [Ideal.top_pow]
  trivial

/-- A monomial `g s^{-e}` is integral over `R[s, I s^{-d}]` iff `g^d` is integral over `I^e`. -/
private lemma isIntegral_monomial_iff {I : Ideal R} {d : ℕ} (hd : 0 < d) (e : ℤ) (g : R) :
    IsIntegral (reesAlg I d) (C g * T (-e)) ↔ IsIntDep (I ^ e.toNat) (g ^ d) := by
  rcases le_or_gt 0 e with he | he
  · lift e to ℕ using he
    rw [Int.toNat_natCast]
    exact ⟨isIntDep_of_isIntegral hd _ _, isIntegral_of_isIntDep hd _ _⟩
  · have h0 : e.toNat = 0 := by omega
    rw [h0]
    refine iff_of_true ?_ (isIntDep_top _ (by simp) _)
    have hT : (T 1 : R[T;T⁻¹]) ∈ reesAlg I d := Algebra.subset_adjoin (Set.mem_insert _ _)
    have : C g * T (-e) ∈ reesAlg I d := by
      refine mul_mem (by simpa using Subalgebra.algebraMap_mem (reesAlg I d) g) ?_
      have : (T (-e) : R[T;T⁻¹]) = T 1 ^ (-e).toNat := by
        rw [T_pow, Int.toNat_of_nonneg (by omega), mul_one]
      rw [this]
      exact pow_mem hT _
    exact isIntegral_of_mem_subalgebra _ this

end ReesAux

/-- For `0 < d`, the sections of the ideal sheaf `J_e(K, d) = weightedSectionIdeal K d e` over an
affine open `U` are exactly the `g ∈ Γ(X, U)` with `g^d` integral over `K^e(U)` (a root of a monic
polynomial whose coefficient of `X^i` lies in `(K^e(U))^(deg p - i)`); so these sets are ideals
compatible with localization at basic opens and form the quasi-coherent ideal sheaf `J_e(K, d)`.
Moreover each `weightedReesAlgebra K d U` is the underlying submodule of a `Γ(X, U)`-subalgebra of
`Γ(X, U)[T;T⁻¹]`. -/
@[mmp "lem_tzn1_cb_sections_localization"]
public theorem coe_weightedSectionIdeal_ideal_and_exists_subalgebra {X : Scheme.{u}}
    (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) :
    (∀ (e : ℤ) (U : X.affineOpens),
      ((weightedSectionIdeal K d e).ideal U : Set Γ(X, U)) =
        {g | ∃ p : Polynomial Γ(X, U), p.Monic ∧ p.eval (g ^ d) = 0 ∧
          ∀ i, p.coeff i ∈ (K ^ e.toNat).ideal U ^ (p.natDegree - i)}) ∧
    ∀ U : X.affineOpens, ∃ A : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹],
      Subalgebra.toSubmodule A = weightedReesAlgebra K d U := by
  have hclos := integralClosure_adjoin_eq_weightedReesAlgebra K hd
  refine ⟨fun e U => ?_, fun U => ?_⟩
  · ext g
    have hmon : g ∈ (weightedSectionIdeal K d e).ideal U ↔
        (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
      refine ⟨fun hg m => ?_, fun h => ?_⟩
      · show (C g * T (-e) : Γ(X, U)[T;T⁻¹]).coeff (-m) ∈ _
        rw [coeff_C_mul_T']
        split_ifs with h
        · rw [show m = e by omega]
          exact hg
        · exact zero_mem _
      · have := h e
        change (C g * T (-e) : Γ(X, U)[T;T⁻¹]).coeff (-e) ∈ _ at this
        rwa [coeff_C_mul_T', if_pos rfl] at this
    have hpow : ∀ n : ℕ, (K ^ n).ideal U = K.ideal U ^ n := fun n => by
      rw [Scheme.IdealSheafData.ideal_pow]; rfl
    change g ∈ (weightedSectionIdeal K d e).ideal U ↔ IsIntDep ((K ^ e.toNat).ideal U) (g ^ d)
    rw [hmon, hpow, ← isIntegral_monomial_iff (I := K.ideal U) hd e g]
    exact (Set.ext_iff.1 (hclos U) _).symm
  · refine ⟨(integralClosure
      (Algebra.adjoin Γ(X, U)
        (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U)))))
      Γ(X, U)[T;T⁻¹]).restrictScalars Γ(X, U), ?_⟩
    ext f
    exact Set.ext_iff.1 (hclos U) f

end MMP

end
