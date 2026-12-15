module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# The Rees algebra of `K^{1/d}` is an integral closure

Let `R` be a ring, `K ⊆ R` an ideal and `d ≥ 1`. In the Laurent polynomial ring `R[s, s⁻¹]`
consider the subring `R[s, K s^{-d}]` generated over `R` by `s` and the elements `k s^{-d}`,
`k ∈ K`. Its integral closure in `R[s, s⁻¹]` consists of the finite sums `∑ₑ gₑ s^{-e}` with
`gₑ ∈ R` for `e ≤ 0` and `gₑ^d ∈ \overline{K^e}` for `e ≥ 1`: it is the Rees algebra
`A(K^{1/d})` of the fractional ideal `K^{1/d}`.

## Main results

* `integralClosure_adjoin_eq_weightedReesAlgebra`: over an affine open `U` of a scheme `X` and
  for an ideal sheaf `K` on `X`, the integral closure of `Γ(X, U)[s, K(U) s^{-d}]` in
  `Γ(X, U)[s, s⁻¹]` is `weightedReesAlgebra K d U`.

## Implementation notes

* Włodarczyk states the result for `Spec R` with `R` a noetherian `ℂ`-algebra. Here it is stated
  over an arbitrary affine open `U` of a scheme, with `R = Γ(X, U)`; the noetherian and `ℂ`-algebra
  hypotheses are not needed, since the integral closure of a `ℤ`-graded subring of a `ℤ`-graded
  ring is graded in general.
* The Laurent polynomial ring is `Γ(X, U)[T;T⁻¹]` with `T = s`, so `s = T 1` and
  `k s^{-d} = C k * T (-d)`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [I. Swanson, C. Huneke, *Integral closure of ideals, rings, and modules*, London Math. Soc.
  Lecture Note Ser. 336], Prop. 5.2.1
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ReesAux

variable {R : Type*} [CommRing R]

/-- The algebra `R[s, I s^{-d}] ⊆ R[s, s⁻¹]`. -/
private noncomputable abbrev reesAlg (I : Ideal R) (d : ℕ) : Subalgebra R R[T;T⁻¹] :=
  Algebra.adjoin R (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (I : Set R)))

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

private lemma coeff_C_mul_T_mul (a : R) (n m : ℤ) (f : R[T;T⁻¹]) :
    (C a * T n * f).coeff m = a * f.coeff (m - n) := by
  rw [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := m - n) (by intro m' _; omega)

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

/-- The monic polynomial `X^m + ∑_{i<m} c_i X^i`. -/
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
    have hmem : ∀ i, C (p.coeff i) * T (-((d * (e * (n - i)) : ℕ) : ℤ)) ∈ reesAlg I d := by
      intro i
      apply mem_reesAlg_of_mem_pow
      rw [pow_mul]
      exact hpc i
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

private lemma eq_sum_single (u : R[T;T⁻¹]) :
    u = ∑ a ∈ u.coeff.support, C (u.coeff a) * T a := by
  apply LaurentPolynomial.ext
  intro b
  rw [← cf_apply b (∑ a ∈ u.coeff.support, C (u.coeff a) * T a), map_sum]
  simp only [cf_apply, coeff_C_mul_T']
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simpa using h

/-- The `R`-algebra map `s^n ↦ s^n u^n` from `R[s, s⁻¹]` to `R[s, s⁻¹][u, u⁻¹]`. -/
private noncomputable def psi : R[T;T⁻¹] →ₐ[R] (R[T;T⁻¹])[T;T⁻¹] :=
  AddMonoidAlgebra.lift R _ ℤ
    { toFun := fun n => C (T (Multiplicative.toAdd n)) * T (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [toAdd_mul, T_add, map_mul]
        ring }

private lemma psi_single (a : R) (n : ℤ) : psi (C a * T n) = C (C a * T n) * T n := by
  rw [← single_eq_C_mul_T, psi, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Algebra.smul_def, single_eq_C_mul_T]
  have h : (algebraMap R R[T;T⁻¹][T;T⁻¹]) a = C (C a) := rfl
  rw [h, ← mul_assoc, ← map_mul]

private lemma psi_eq_sum (u : R[T;T⁻¹]) :
    psi u = ∑ a ∈ u.coeff.support, C (C (u.coeff a) * T a) * T a := by
  conv_lhs => rw [eq_sum_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => psi_single _ _

private lemma psi_coeff (u : R[T;T⁻¹]) (n : ℤ) :
    (psi u).coeff n = C (u.coeff n) * T n := by
  rw [psi_eq_sum, ← cf_apply n (∑ a ∈ u.coeff.support, C (C (u.coeff a) * T a) * T a), map_sum]
  simp only [cf_apply, coeff_C_mul_T']
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : u.coeff n = 0 := by simpa using h
    simp [this]

private lemma toLaurent_coeff (p : Polynomial R) (k : ℕ) :
    (Polynomial.toLaurent p).coeff k = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add', hp, hq, Polynomial.coeff_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, coeff_C_mul_T',
      Polynomial.coeff_C_mul_X_pow]
    simp

/-- A lower bound `-lowbd u` for the degrees occurring in `u`. -/
private noncomputable def lowbd (u : R[T;T⁻¹]) : ℕ := u.coeff.support.sup fun a => (-a).toNat

private lemma lowbd_spec (u : R[T;T⁻¹]) : ∀ a ∈ u.coeff.support, -(lowbd u : ℤ) ≤ a := by
  intro a ha
  have := Finset.le_sup (f := fun a : ℤ => (-a).toNat) ha
  unfold lowbd
  omega

/-- The polynomial `u^{(A)} = ∑ₐ uₐ sᵃ Xᵃ⁺ᴬ ∈ R[s, s⁻¹][X]`. -/
private noncomputable def shp (A : ℕ) (u : R[T;T⁻¹]) : Polynomial R[T;T⁻¹] :=
  ∑ a ∈ u.coeff.support, Polynomial.C (C (u.coeff a) * T a) * Polynomial.X ^ (a + A).toNat

private lemma toLaurent_shp (A : ℕ) (u : R[T;T⁻¹]) (h : ∀ a ∈ u.coeff.support, -(A : ℤ) ≤ a) :
    Polynomial.toLaurent (shp A u) = T A * psi u := by
  rw [shp, map_sum, psi_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.toLaurent_C_mul_X_pow, mul_comm (T (A : ℤ)), mul_assoc, ← T_add]
  congr 2
  have := h a ha
  omega

private lemma le_mul_wt {d : ℕ} (hd : 0 < d) (n : ℤ) : -n ≤ (d : ℤ) * (wt d n : ℕ) := by
  unfold wt
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set x := (-n).toNat
  have hx : x + d < ((x + d) / (d + 1) + 1) * (d + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have : x ≤ (d + 1) * ((x + d) / (d + 1)) := by nlinarith
  have h2 : -n ≤ (x : ℤ) := by omega
  have h3 : (x : ℤ) ≤ ((d + 1) * ((x + d) / (d + 1)) : ℕ) := by exact_mod_cast this
  push_cast at h3 ⊢
  omega

/-- `R[s, I s^{-d}]` is graded. -/
private lemma monomial_mem_reesAlg {I : Ideal R} {d : ℕ} (hd : 0 < d) {s : R[T;T⁻¹]}
    (hs : s ∈ reesAlg I d) (n : ℤ) : C (s.coeff n) * T n ∈ reesAlg I d := by
  have h1 := mem_reesAlg_of_mem_pow I d (wt d n) _ (coeff_mem_pow_wt hd hs n)
  have hT : (T 1 : R[T;T⁻¹]) ∈ reesAlg I d := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : (T (n + (d * wt d n : ℕ)) : R[T;T⁻¹]) ∈ reesAlg I d := by
    have hnn : 0 ≤ n + ((d * wt d n : ℕ) : ℤ) := by
      have := le_mul_wt hd n
      push_cast
      omega
    have : (T (n + (d * wt d n : ℕ)) : R[T;T⁻¹]) = T 1 ^ (n + (d * wt d n : ℕ)).toNat := by
      rw [T_pow, Int.toNat_of_nonneg hnn, mul_one]
    rw [this]
    exact pow_mem hT _
  have := mul_mem h1 h2
  convert this using 1
  rw [mul_assoc, ← T_add]
  congr 2
  ring

section Graded

attribute [local instance] Polynomial.algebra

/-- `shp` for an element all of whose homogeneous components lie in the subalgebra `S`, with
coefficients in `S`. -/
private noncomputable def shpS (S : Subalgebra R R[T;T⁻¹])
    (hS : ∀ s ∈ S, ∀ n, C (s.coeff n) * T n ∈ S) (A : ℕ) (u : R[T;T⁻¹]) (hu : u ∈ S) :
    Polynomial S :=
  ∑ a ∈ u.coeff.support, Polynomial.C (⟨C (u.coeff a) * T a, hS u hu a⟩ : S) *
    Polynomial.X ^ (a + A).toNat

private lemma map_shpS (S : Subalgebra R R[T;T⁻¹])
    (hS : ∀ s ∈ S, ∀ n, C (s.coeff n) * T n ∈ S) (A : ℕ) (u : R[T;T⁻¹]) (hu : u ∈ S) :
    (shpS S hS A u hu).map (algebraMap S R[T;T⁻¹]) = shp A u := by
  simp [shpS, shp, Polynomial.map_sum]

private lemma exists_isIntegral_shp [Nontrivial R] (S : Subalgebra R R[T;T⁻¹])
    (hS : ∀ s ∈ S, ∀ n, C (s.coeff n) * T n ∈ S) {f : R[T;T⁻¹]} (hf : IsIntegral S f) :
    ∃ A : ℕ, (∀ a ∈ f.coeff.support, -(A : ℤ) ≤ a) ∧ IsIntegral (Polynomial S) (shp A f) := by
  obtain ⟨P, hPm, hP⟩ := hf
  set m := P.natDegree with hm
  set A : ℕ := lowbd f + ∑ i ∈ Finset.range m, lowbd ((P.coeff i : S) : R[T;T⁻¹]) with hA
  have hAf : ∀ a ∈ f.coeff.support, -(A : ℤ) ≤ a := by
    intro a ha
    have := lowbd_spec f a ha
    have : lowbd f ≤ A := Nat.le_add_right _ _
    omega
  have hAi : ∀ i < m, ∀ a ∈ ((P.coeff i : S) : R[T;T⁻¹]).coeff.support,
      -((A * (m - i) : ℕ) : ℤ) ≤ a := by
    intro i hi a ha
    have h1 := lowbd_spec _ a ha
    have h2 : lowbd ((P.coeff i : S) : R[T;T⁻¹]) ≤ A :=
      (Finset.single_le_sum (f := fun i => lowbd ((P.coeff i : S) : R[T;T⁻¹]))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans (Nat.le_add_left _ _)
    have h3 : A ≤ A * (m - i) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set c : ℕ → Polynomial S := fun i =>
    shpS S hS (A * (m - i)) ((P.coeff i : S) : R[T;T⁻¹]) (P.coeff i).2 with hc
  obtain ⟨Q, hQm, hQd, hQc, -⟩ := exists_monic_natDegree_eq m c
  refine ⟨A, hAf, Q, hQm, ?_⟩
  apply Polynomial.toLaurent_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range, hQd,
    Finset.sum_range_succ]
  have hcoef : ∀ i < m, (Polynomial.toLaurent.comp (algebraMap (Polynomial S)
      (Polynomial R[T;T⁻¹]))) (Q.coeff i) =
      T ((A * (m - i) : ℕ) : ℤ) * psi ((P.coeff i : S) : R[T;T⁻¹]) := by
    intro i hi
    rw [hQc i hi, RingHom.comp_apply, Polynomial.algebraMap_def]
    change Polynomial.toLaurent ((c i).map (algebraMap S R[T;T⁻¹])) = _
    rw [hc]
    dsimp only
    rw [map_shpS, toLaurent_shp _ _ (hAi i hi)]
  have hF : Polynomial.toLaurent (shp A f) = T (A : ℤ) * psi f := toLaurent_shp A f hAf
  have hQm' : Q.coeff m = 1 := by
    have := hQm.coeff_natDegree
    rwa [hQd] at this
  have hP1 : P.coeff m = 1 := hPm.coeff_natDegree
  have hP' : ∑ i ∈ Finset.range m, ((P.coeff i : S) : R[T;T⁻¹]) * f ^ i + f ^ m = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP1] at hP
    simpa using hP
  have hP'' := congrArg psi hP'
  rw [map_add, map_sum, map_pow, map_zero] at hP''
  simp only [map_mul, map_pow] at hP''
  have hsum : ∑ i ∈ Finset.range m, (Polynomial.toLaurent.comp (algebraMap (Polynomial S)
      (Polynomial R[T;T⁻¹]))) (Q.coeff i) * (Polynomial.toLaurent (shp A f)) ^ i =
      ∑ i ∈ Finset.range m, T ((A * (m - i) : ℕ) : ℤ) * psi ((P.coeff i : S) : R[T;T⁻¹]) *
      (T (A : ℤ) * psi f) ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [hcoef i (Finset.mem_range.1 hi), hF]
  rw [hsum, RingHom.comp_apply, hQm', map_one, map_one, one_mul, hF]
  have e1 : ∀ i < m, (T ((A * (m - i) : ℕ) : ℤ) : R[T;T⁻¹][T;T⁻¹]) * (T (A : ℤ)) ^ i =
      T ((A * m : ℕ) : ℤ) := by
    intro i hi
    rw [T_pow, ← T_add]
    congr 1
    push_cast [Nat.cast_sub hi.le]
    ring
  have : ∑ i ∈ Finset.range m, T ((A * (m - i) : ℕ) : ℤ) * psi ((P.coeff i : S) : R[T;T⁻¹]) *
      (T (A : ℤ) * psi f) ^ i =
      T ((A * m : ℕ) : ℤ) * ∑ i ∈ Finset.range m, psi ((P.coeff i : S) : R[T;T⁻¹]) * psi f ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← e1 i (Finset.mem_range.1 hi), mul_pow]
    ring
  rw [this]
  have e2 : (T (A : ℤ) * psi f) ^ m = T ((A * m : ℕ) : ℤ) * psi f ^ m := by
    rw [mul_pow, T_pow]
    push_cast
    ring_nf
  rw [e2, ← mul_add, hP'', mul_zero]

/-- The integral closure of a `ℤ`-graded subalgebra of `R[s, s⁻¹]` is graded. -/
private lemma isIntegral_monomial_of_isIntegral (S : Subalgebra R R[T;T⁻¹])
    (hS : ∀ s ∈ S, ∀ n, C (s.coeff n) * T n ∈ S) {f : R[T;T⁻¹]} (hf : IsIntegral S f) (n : ℤ) :
    IsIntegral S (C (f.coeff n) * T n) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (C (f.coeff n) * T n) 0]
    exact isIntegral_zero
  obtain ⟨A, hAf, hint⟩ := exists_isIntegral_shp S hS hf
  by_cases hn : 0 ≤ n + A
  · have := hint.coeff (n + A).toNat
    have hk : (((n + A).toNat : ℕ) : ℤ) = n + A := Int.toNat_of_nonneg hn
    rw [← toLaurent_coeff, toLaurent_shp A f hAf] at this
    have h1 : (T (A : ℤ) : R[T;T⁻¹][T;T⁻¹]) = C 1 * T (A : ℤ) := by simp
    rw [h1, coeff_C_mul_T_mul, hk, psi_coeff] at this
    simpa using this
  · have : f.coeff n = 0 := by
      by_contra h
      have := hAf n (by simpa using h)
      omega
    rw [this]
    simp [isIntegral_zero]

end Graded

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
  · have : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
    constructor
    · intro h
      rw [← this] at h
      exact isIntDep_of_isIntegral hd _ _ h
    · intro h
      rw [← this]
      exact isIntegral_of_isIntDep hd _ _ h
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

/-- The ideal of those `g ∈ R` for which `g s^{-e}` is integral over `R[s, I s^{-d}]`. -/
private noncomputable def reesCoeffIdeal (I : Ideal R) (d : ℕ) (e : ℤ) : Ideal R where
  carrier := {g | IsIntegral (reesAlg I d) (C g * T (-e))}
  add_mem' {a b} ha hb := by
    have := ha.add hb
    simpa [map_add, add_mul] using this
  zero_mem' := by simp [isIntegral_zero]
  smul_mem' c x hx := by
    have hc : IsIntegral (reesAlg I d) (C c) :=
      isIntegral_of_mem_subalgebra _ (by simpa using Subalgebra.algebraMap_mem (reesAlg I d) c)
    have := hc.mul hx
    simpa [smul_eq_mul, map_mul, mul_assoc] using this

private lemma mem_reesCoeffIdeal_iff {I : Ideal R} {d : ℕ} (hd : 0 < d) (e : ℤ) (g : R) :
    g ∈ reesCoeffIdeal I d e ↔ IsIntDep (I ^ e.toNat) (g ^ d) :=
  isIntegral_monomial_iff hd e g

private lemma mem_integralClosure_iff_coeff {I : Ideal R} {d : ℕ} (hd : 0 < d)
    (f : R[T;T⁻¹]) : IsIntegral (reesAlg I d) f ↔ ∀ e : ℤ, f.coeff (-e) ∈ reesCoeffIdeal I d e := by
  constructor
  · intro hf e
    exact isIntegral_monomial_of_isIntegral _ (fun s hs n => monomial_mem_reesAlg hd hs n) hf (-e)
  · intro h
    rw [eq_sum_single f]
    refine IsIntegral.sum _ fun a _ => ?_
    have := h (-a)
    rw [neg_neg] at this
    simpa [reesCoeffIdeal] using this

/-- Equations of integral dependence, as data. -/
private lemma isIntDep_iff (J : Ideal R) (x : R) :
    IsIntDep J x ↔ ∃ (n : ℕ) (a : ℕ → R), (∀ i < n, a i ∈ J ^ (n - i)) ∧
      x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0 := by
  constructor
  · rintro ⟨p, hpm, hpe, hpc⟩
    refine ⟨p.natDegree, p.coeff, fun i _ => hpc i, ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, one_mul,
      add_comm] at hpe
    exact hpe
  · rintro ⟨n, a, ha, h⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · refine ⟨0, ?_, by simp, by simp⟩
      simp [Polynomial.Monic, Subsingleton.elim (0 : R) 1]
    obtain ⟨q, hqm, hqd, hqc, hqe⟩ := exists_monic_natDegree_eq n a
    refine ⟨q, hqm, by rw [hqe]; exact h, fun i => ?_⟩
    rw [hqd]
    rcases lt_trichotomy i n with hi | hi | hi
    · rw [hqc i hi]
      exact ha i hi
    · subst hi
      have : q.coeff q.natDegree = 1 := hqm.coeff_natDegree
      rw [hqd] at this
      rw [this]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _

private lemma IsIntDep.map {R' : Type*} [CommRing R'] (φ : R →+* R') {J : Ideal R} {x : R}
    (h : IsIntDep J x) : IsIntDep (J.map φ) (φ x) := by
  rw [isIntDep_iff] at h ⊢
  obtain ⟨n, a, ha, h⟩ := h
  refine ⟨n, fun i => φ (a i), fun i hi => ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (ha i hi)
  · simpa using congrArg φ h

private lemma IsIntDep.mul_left {J : Ideal R} {x : R} (h : IsIntDep J x) (r : R) :
    IsIntDep J (r * x) := by
  rw [isIntDep_iff] at h ⊢
  obtain ⟨n, a, ha, h⟩ := h
  refine ⟨n, fun i => r ^ (n - i) * a i, fun i hi => Ideal.mul_mem_left _ _ (ha i hi), ?_⟩
  have : ∀ i ∈ Finset.range n, r ^ (n - i) * a i * (r * x) ^ i = r ^ n * (a i * x ^ i) := by
    intro i hi
    have hi' : i ≤ n := (Finset.mem_range.1 hi).le
    have : r ^ n = r ^ (n - i) * r ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this, mul_pow]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, mul_pow]
  calc r ^ n * x ^ n + r ^ n * ∑ i ∈ Finset.range n, a i * x ^ i
      = r ^ n * (x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma isIntDep_zero (J : Ideal R) : IsIntDep J 0 := by
  rw [isIntDep_iff]
  exact ⟨1, fun _ => 0, fun i hi => by simp, by simp⟩

section Loc

variable {R' : Type*} [CommRing R'] [Algebra R R'] {f : R} [IsLocalization.Away f R']

private lemma exists_pow_mul_eq_of_mem_map {J : Ideal R} {c : R'}
    (hc : c ∈ J.map (algebraMap R R')) :
    ∃ (k : ℕ) (b : R), b ∈ J ∧ c * algebraMap R R' f ^ k = algebraMap R R' b := by
  obtain ⟨⟨b, s⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) R').1 hc
  obtain ⟨k, hk⟩ := s.2
  refine ⟨k, b.1, b.2, ?_⟩
  simp only at h
  rw [← h, ← hk, map_pow]

private lemma exists_pow_mul_isIntDep {J : Ideal R} {x : R}
    (h : IsIntDep (J.map (algebraMap R R')) (algebraMap R R' x)) :
    ∃ N : ℕ, IsIntDep J (f ^ N * x) := by
  rw [isIntDep_iff] at h
  obtain ⟨n, a, ha, h⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
    have : algebraMap R R' 1 = 0 := by simpa using h
    obtain ⟨⟨m, k, hk⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) R' 1).1 this
    refine ⟨k, ?_⟩
    simp only [mul_one] at hm
    rw [← hk] at hm
    simp only at hm
    rw [hm, zero_mul]
    exact isIntDep_zero J
  have h1 : ∀ i : ℕ, ∃ (k : ℕ) (b : R), i < n →
      (b ∈ J ^ (n - i) ∧ a i * algebraMap R R' f ^ k = algebraMap R R' b) := by
    intro i
    by_cases hi : i < n
    · have := ha i hi
      rw [← Ideal.map_pow] at this
      obtain ⟨k, b, hb, hk⟩ := exists_pow_mul_eq_of_mem_map (f := f) this
      exact ⟨k, b, fun _ => ⟨hb, hk⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose k b hb using h1
  set K := (Finset.range n).sup k with hK
  set φ := algebraMap R R' with hφ
  -- the elements `γ i ∈ J ^ (n - i)` with `a i * φ f ^ (K * (n - i)) = φ (γ i)`
  have h2 : ∀ i < n, ∃ γ : R, γ ∈ J ^ (n - i) ∧ a i * φ f ^ (K * (n - i)) = φ γ := by
    intro i hi
    obtain ⟨hb1, hb2⟩ := hb i hi
    have hki : k i ≤ K := Finset.le_sup (f := k) (Finset.mem_range.2 hi)
    refine ⟨b i * f ^ (K - k i + K * (n - i - 1)), Ideal.mul_mem_right _ _ hb1, ?_⟩
    have e : K * (n - i) = k i + (K - k i + K * (n - i - 1)) := by
      have : n - i = (n - i - 1) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      omega
    rw [e, pow_add, ← mul_assoc, hb2, map_mul, map_pow]
  choose! γ hγ using h2
  set y := f ^ K * x with hy
  have h3 : φ (y ^ n + ∑ i ∈ Finset.range n, γ i * y ^ i) = 0 := by
    have h4 : φ (y ^ n + ∑ i ∈ Finset.range n, γ i * y ^ i) =
        φ f ^ (K * n) * (φ x ^ n + ∑ i ∈ Finset.range n, a i * φ x ^ i) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum]
      congr 1
      · rw [hy, map_pow, map_mul, mul_pow, map_pow, ← pow_mul]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have e : φ f ^ (K * n) = φ f ^ (K * (n - i)) * (φ f ^ K) ^ i := by
          rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi'.le]
        rw [map_mul, ← (hγ i hi').2, map_pow, hy, map_mul, map_pow, e]
        ring
    rw [h4, h, mul_zero]
  obtain ⟨⟨m, L, hL⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) R' _).1 h3
  simp only at hm
  rw [← hL] at hm
  refine ⟨L + K, ?_⟩
  rw [isIntDep_iff]
  refine ⟨n, fun i => f ^ (L * (n - i)) * γ i, fun i hi => ?_, ?_⟩
  · exact Ideal.mul_mem_left _ _ (hγ i hi).1
  · have e1 : ∀ i ∈ Finset.range n, f ^ (L * (n - i)) * γ i * (f ^ (L + K) * x) ^ i =
        f ^ (L * n) * (γ i * y ^ i) := by
      intro i hi
      have hi' := (Finset.mem_range.1 hi).le
      have e : f ^ (L * n) = f ^ (L * (n - i)) * (f ^ L) ^ i := by
        rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi']
      rw [hy, e, pow_add, mul_pow, mul_pow]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    have e2 : (f ^ (L + K) * x) ^ n = f ^ (L * n) * y ^ n := by
      rw [hy, pow_add, mul_pow, mul_pow, ← pow_mul]
      ring
    rw [e2, ← mul_add]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.mul_succ, pow_add, mul_assoc, hm, mul_zero]

include f in
/-- The ideals `{g | g s^{-e} integral over R[s, I s^{-d}]}` are compatible with localization at
a single element `f`. -/
private lemma map_reesCoeffIdeal {I : Ideal R} {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (reesCoeffIdeal I d e).map (algebraMap R R') =
      reesCoeffIdeal (I.map (algebraMap R R')) d e := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, mem_reesCoeffIdeal_iff hd]
    rw [mem_reesCoeffIdeal_iff hd] at hg
    have := hg.map (algebraMap R R')
    rwa [← Ideal.map_pow, ← map_pow]
  · intro g' hg'
    rw [mem_reesCoeffIdeal_iff hd] at hg'
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := R') f g'
    have h1 := hg'.mul_left (algebraMap R R' f ^ (n * d))
    have h2 : algebraMap R R' f ^ (n * d) * g' ^ d = algebraMap R R' (a ^ d) := by
      rw [map_pow, ← ha, mul_pow, ← pow_mul, mul_comm]
    rw [h2, ← Ideal.map_pow] at h1
    obtain ⟨N, hN⟩ := exists_pow_mul_isIntDep (f := f) h1
    have h3 : IsIntDep (I ^ e.toNat) ((f ^ N * a) ^ d) := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have := hN.mul_left (f ^ (N * d'))
      convert this using 1
      rw [mul_pow, ← pow_mul]
      ring
    have h4 : f ^ N * a ∈ reesCoeffIdeal I d e := (mem_reesCoeffIdeal_iff hd e _).2 h3
    have h5 : g' * algebraMap R R' f ^ (n + N) ∈ (reesCoeffIdeal I d e).map (algebraMap R R') := by
      have : g' * algebraMap R R' f ^ (n + N) = algebraMap R R' (f ^ N * a) := by
        rw [pow_add, ← mul_assoc, ha, map_mul, map_pow, mul_comm]
      rw [this]
      exact Ideal.mem_map_of_mem _ h4
    exact (Ideal.mul_unit_mem_iff_mem _
      ((IsLocalization.Away.algebraMap_isUnit (S := R') f).pow _)).1 h5

end Loc

end ReesAux

/-- The sections of `J_e(K, d)` over an affine open `U` are the `g` for which `g s^{-e}` is
integral over `Γ(X, U)[s, K(U) s^{-d}]`. -/
private lemma weightedSectionIdeal_ideal_eq {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (e : ℤ) (U : X.affineOpens) :
    (weightedSectionIdeal K d e).ideal U = reesCoeffIdeal (K.ideal U) d e := by
  let S : X.IdealSheafData :=
    { ideal := fun V => reesCoeffIdeal (K.ideal V) d e
      map_ideal_basicOpen := by
        intro V f
        letI : Algebra Γ(X, V) Γ(X, X.affineBasicOpen f) :=
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
        haveI : IsLocalization.Away f Γ(X, X.affineBasicOpen f) :=
          V.2.isLocalization_basicOpen f
        change Ideal.map (algebraMap Γ(X, V) Γ(X, X.affineBasicOpen f))
          (reesCoeffIdeal (K.ideal V) d e) = _
        rw [map_reesCoeffIdeal (f := f) hd e, ← K.map_ideal_basicOpen V f]
        rfl }
  have hdef : weightedSectionIdeal K d e = Scheme.IdealSheafData.ofIdeals S.ideal := by
    unfold weightedSectionIdeal
    congr 1
    funext V
    have : {g : Γ(X, V) | ∃ p : Polynomial Γ(X, V), p.Monic ∧ p.eval (g ^ d) = 0 ∧
        ∀ i, p.coeff i ∈ (K ^ e.toNat).ideal V ^ (p.natDegree - i)} =
        (S.ideal V : Set Γ(X, V)) := by
      ext g
      change IsIntDep ((K ^ e.toNat).ideal V) (g ^ d) ↔ g ∈ reesCoeffIdeal (K.ideal V) d e
      rw [mem_reesCoeffIdeal_iff hd, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    rw [this, Ideal.span_eq]
  rw [hdef, Scheme.IdealSheafData.ofIdeals_ideal]

/-- **The Rees algebra of `K^{1/d}` is an integral closure.** For an affine open `U` of a scheme
`X`, an ideal sheaf `K` on `X` and `d ≥ 1`, the integral closure of the subring
`Γ(X, U)[s, K(U) s^{-d}]` of `Γ(X, U)[s, s⁻¹]` (with `s = T`) is the Rees algebra
`A(K^{1/d})(U) = ⨁ₑ J_e(K, d)(U) s^{-e}`. -/
@[mmp "lem_tzn1_cb_rees_integral_closure"]
public theorem integralClosure_adjoin_eq_weightedReesAlgebra {X : Scheme.{u}}
    (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) (U : X.affineOpens) :
    ((integralClosure
        (Algebra.adjoin Γ(X, U)
          (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U)))))
        Γ(X, U)[T;T⁻¹] : Subalgebra _ Γ(X, U)[T;T⁻¹]) : Set Γ(X, U)[T;T⁻¹]) =
      weightedReesAlgebra K d U := by
  ext f
  change f ∈ integralClosure _ _ ↔ f ∈ weightedReesAlgebra K d U
  rw [mem_integralClosure_iff]
  refine ⟨fun hf e => ?_, fun hf => ?_⟩
  · rw [weightedSectionIdeal_ideal_eq K hd e U]
    exact (mem_integralClosure_iff_coeff hd f).1 hf e
  · refine (mem_integralClosure_iff_coeff hd f).2 fun e => ?_
    have := hf e
    rwa [weightedSectionIdeal_ideal_eq K hd e U] at this

end MMP

end
