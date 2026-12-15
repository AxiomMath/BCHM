module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import Mathlib.RingTheory.Ideal.BigOperators

/-!
# Weighted section ideals form a multiplicative filtration

Let `X` be a scheme, `K ⊆ 𝒪_X` an ideal sheaf and `d` a natural number. For `e ∈ ℤ` the
*ideal of sections of weight `e`* of `K^{1/d}` is the ideal sheaf `J_e = J_e(K, d) ⊆ 𝒪_X`
(`weightedSectionIdeal K d e`) whose sections over an affine open `U` are the `g ∈ 𝒪_X(U)` with
`g^d` integral over `K(U)^e` for `e ≥ 1`, and `J_e = 𝒪_X` for `e ≤ 0`. The ideal sheaves `J_e`
form a decreasing multiplicative filtration of `𝒪_X` indexed by `e ∈ ℤ`: `J_e J_f ⊆ J_{e+f}` and
`J_{e+1} ⊆ J_e` for all `e, f ∈ ℤ`.

## Main results

* `weightedSectionIdeal_mul_le_and_antitone`: `J_e * J_f ≤ J_{e+f}` for all `e, f`, and `e ↦ J_e`
  is antitone.

## Implementation notes

* Each `J_e` is an `AlgebraicGeometry.Scheme.IdealSheafData`, so it is an ideal sheaf by its type.
* The inclusions `J_{e+1} ⊆ J_e` for all `e ∈ ℤ` are stated as `Antitone fun e ↦ J_e`.
* `weightedSectionIdeal_mul_le_and_antitone` holds for an arbitrary scheme `X`, ideal sheaf `K`
  and `d : ℕ`, without noetherianity, coherence of `K`, a base field or `d ≥ 1`.
* The product of an element integral over an ideal `A` and an element integral over an ideal `B`
  is integral over `A * B`. This is proved by making both elements integral over the subalgebra
  of `R[X₀, X₁]` of polynomials whose coefficient of `X₀ ^ i * X₁ ^ j` lies in `A ^ i * B ^ j`,
  and reading off the coefficients of bidegree `(k, k)` of an integral equation of the product.

## References

* J. Włodarczyk, *Cobordant blow-ups*, arXiv:2203.03090.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section IntegralDependence

open Polynomial

variable {R : Type*} [CommRing R]

/-- `w` is a root of a monic polynomial whose coefficient of `X^i` lies in `A^(deg - i)`. -/
private def IsIntDep (A : Ideal R) (w : R) : Prop :=
  ∃ p : R[X], p.Monic ∧ p.eval w = 0 ∧ ∀ i, p.coeff i ∈ A ^ (p.natDegree - i)

/-- The same notion as an equation `w ^ n + ∑_{i < n} aᵢ w ^ i = 0` with `aᵢ ∈ A ^ (n - i)`. -/
private def LowDep (A : Ideal R) (w : R) : Prop :=
  ∃ (n : ℕ) (a : ℕ → R), (∀ i < n, a i ∈ A ^ (n - i)) ∧
    w ^ n + ∑ i ∈ Finset.range n, a i * w ^ i = 0

private lemma lowDep_of_isIntDep {A : Ideal R} {w : R} (h : IsIntDep A w) : LowDep A w := by
  obtain ⟨p, hm, hw, hc⟩ := h
  refine ⟨p.natDegree, p.coeff, fun i _ => hc i, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hw
  rwa [add_comm]

private lemma isIntDep_of_lowDep {A : Ideal R} {w : R} (h : LowDep A w) : IsIntDep A w := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨1, monic_one, Subsingleton.elim _ _, fun i => ?_⟩
    rw [Subsingleton.elim ((1 : R[X]).coeff i) 0]
    exact zero_mem _
  obtain ⟨n, a, ha, hw⟩ := h
  set q : R[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ) with hq
  have hdeg : q.degree < n := degree_sum_fin_lt _
  have hmon : (X ^ n + q).Monic := monic_X_pow_add hdeg
  have hnat : (X ^ n + q).natDegree = n := by
    rw [natDegree_eq_of_degree_eq_some]
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hcoeff : ∀ i < n, (X ^ n + q).coeff i = a i := by
    intro i hi
    rw [coeff_add, coeff_X_pow, if_neg hi.ne, zero_add, hq, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  have hl : (X ^ n + q).coeff n = 1 := by simpa [hnat] using hmon.coeff_natDegree
  refine ⟨X ^ n + q, hmon, ?_, fun i => ?_⟩
  · rw [hq]
    simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C]
    rw [Fin.sum_univ_eq_sum_range (fun i => a i * w ^ i) n]
    exact hw
  · rw [hnat]
    rcases lt_trichotomy i n with hi | hi | hi
    · rw [hcoeff i hi]; exact ha i hi
    · rw [hi, hl, Nat.sub_self, pow_zero, Ideal.one_eq_top]; trivial
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hnat]; exact hi)]; exact zero_mem _

private lemma LowDep.mono {A B : Ideal R} {w : R} (hAB : A ≤ B) (h : LowDep A w) :
    LowDep B w := by
  obtain ⟨n, a, ha, hw⟩ := h
  refine ⟨n, a, fun i hi => ?_, hw⟩
  exact Ideal.pow_right_mono hAB (n - i) (ha i hi)

end IntegralDependence

section ProductOfIntegral

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- The subalgebra of `R[X₀, X₁]` of polynomials whose coefficient of `X₀ ^ i * X₁ ^ j` lies in
`A ^ i * B ^ j`. -/
private noncomputable def biRees (A B : Ideal R) : Subalgebra R (MvPolynomial (Fin 2) R) where
  carrier := {f | ∀ m, f.coeff m ∈ A ^ (m 0) * B ^ (m 1)}
  mul_mem' := by
    intro f g hf hg m
    rw [MvPolynomial.coeff_mul]
    refine Ideal.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : m 0 = x.1 0 + x.2 0 := by rw [← hx]; rfl
    have h1 : m 1 = x.1 1 + x.2 1 := by rw [← hx]; rfl
    rw [h0, h1]
    have : A ^ (x.1 0 + x.2 0) * B ^ (x.1 1 + x.2 1) =
        (A ^ x.1 0 * B ^ x.1 1) * (A ^ x.2 0 * B ^ x.2 1) := by ring
    rw [this]
    exact Ideal.mul_mem_mul (hf _) (hg _)
  add_mem' := by
    intro f g hf hg m
    rw [MvPolynomial.coeff_add]
    exact add_mem (hf m) (hg m)
  algebraMap_mem' := by
    intro r m
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · exact zero_mem _

private lemma mem_biRees {A B : Ideal R} {f : MvPolynomial (Fin 2) R} :
    f ∈ biRees A B ↔ ∀ m, f.coeff m ∈ A ^ (m 0) * B ^ (m 1) := Iff.rfl

private lemma C_mul_X_pow_mem_biRees_left {A B : Ideal R} (k : ℕ) (r : R) (hr : r ∈ A ^ k) :
    (C r * X 0 ^ k : MvPolynomial (Fin 2) R) ∈ biRees A B := by
  rw [C_mul_X_pow_eq_monomial, mem_biRees]
  intro m
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    simpa [Finsupp.single_apply] using hr
  · exact zero_mem _

private lemma C_mul_X_pow_mem_biRees_right {A B : Ideal R} (k : ℕ) (r : R) (hr : r ∈ B ^ k) :
    (C r * X 1 ^ k : MvPolynomial (Fin 2) R) ∈ biRees A B := by
  rw [C_mul_X_pow_eq_monomial, mem_biRees]
  intro m
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    simpa [Finsupp.single_apply] using hr
  · exact zero_mem _

private lemma isIntegral_C_mul_X {A : Ideal R} {x : R}
    (D : Subalgebra R (MvPolynomial (Fin 2) R)) (j : Fin 2)
    (hD : ∀ (k : ℕ) (r : R), r ∈ A ^ k → (C r * X j ^ k : MvPolynomial (Fin 2) R) ∈ D)
    (hx : LowDep A x) : IsIntegral D (C x * X j : MvPolynomial (Fin 2) R) := by
  obtain ⟨n, a, ha, hw⟩ := hx
  let f : Fin n → D := fun i => ⟨C (a i) * X j ^ (n - i), hD _ _ (ha i i.2)⟩
  refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have hsum : ∀ i : Fin n, (algebraMap D (MvPolynomial (Fin 2) R)) (f i) *
      (C x * X j) ^ (i : ℕ) = X j ^ n * C (a i * x ^ (i : ℕ)) := by
    intro i
    show (C (a i) * X j ^ (n - i)) * _ = _
    have : (X j : MvPolynomial (Fin 2) R) ^ n = X j ^ (n - i) * X j ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel i.2.le]
    rw [this, mul_pow, map_mul, map_pow]; ring
  rw [Finset.sum_congr rfl (fun i _ => hsum i), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => (C (a i * x ^ i) : MvPolynomial (Fin 2) R)) n]
  have h0 : (C (x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i) : MvPolynomial (Fin 2) R) = 0 := by
    rw [hw, map_zero]
  rw [map_add, map_pow, map_sum] at h0
  linear_combination (X j : MvPolynomial (Fin 2) R) ^ n * h0

/-- The exponent `(i, i)` of `X₀ ^ i * X₁ ^ i`. -/
private noncomputable def mu (i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 i

private lemma mu_apply_zero (i : ℕ) : mu i 0 = i := by simp [mu, Finsupp.single_apply]

private lemma mu_apply_one (i : ℕ) : mu i 1 = i := by simp [mu, Finsupp.single_apply]

private lemma mu_zero : mu 0 = 0 := by simp [mu]

private lemma mu_le {i k : ℕ} (h : i ≤ k) : mu i ≤ mu k := by
  rw [Finsupp.le_def]; intro j; fin_cases j <;> simp [mu, Finsupp.single_apply, h]

private lemma mu_sub {i k : ℕ} (h : i ≤ k) : mu k - mu i = mu (k - i) := by
  ext j; fin_cases j <;> simp [mu, Finsupp.single_apply]

private lemma mul_pow_eq_monomial (x y : R) (i : ℕ) :
    ((C x * X 0) * (C y * X 1) : MvPolynomial (Fin 2) R) ^ i =
      monomial (mu i) ((x * y) ^ i) := by
  have h : ((C x * X 0) * (C y * X 1) : MvPolynomial (Fin 2) R) = monomial (mu 1) (x * y) := by
    simp only [mu, C_mul_X_eq_monomial, monomial_mul, one_smul]
  have h' : i • mu 1 = mu i := by
    ext j; fin_cases j <;> simp [mu, Finsupp.single_apply]
  rw [h, monomial_pow, h']

/-- The product of an element integral over `A` and an element integral over `B` is integral
over `A * B`. -/
private lemma LowDep.mul {A B : Ideal R} {x y : R} (hx : LowDep A x) (hy : LowDep B y) :
    LowDep (A * B) (x * y) := by
  have h1 := isIntegral_C_mul_X (biRees A B) 0
    (fun k r hr => C_mul_X_pow_mem_biRees_left k r hr) hx
  have h2 := isIntegral_C_mul_X (biRees A B) 1
    (fun k r hr => C_mul_X_pow_mem_biRees_right k r hr) hy
  obtain ⟨P, hPm, hP⟩ := h1.mul h2
  set k := P.natDegree with hk
  rw [Polynomial.eval₂_eq_sum_range] at hP
  simp only [mul_pow_eq_monomial] at hP
  have h3 := congrArg (fun p : MvPolynomial (Fin 2) R => p.coeff (mu k)) hP
  rw [coeff_sum, MvPolynomial.coeff_zero] at h3
  have key : ∀ i ∈ Finset.range (k + 1),
      (algebraMap (biRees A B) (MvPolynomial (Fin 2) R) (P.coeff i) *
        monomial (mu i) ((x * y) ^ i)).coeff (mu k) =
      (algebraMap (biRees A B) (MvPolynomial (Fin 2) R) (P.coeff i)).coeff (mu (k - i)) *
        (x * y) ^ i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_mul_monomial', if_pos (mu_le hik), mu_sub hik]
  rw [Finset.sum_congr rfl key, Finset.sum_range_succ] at h3
  refine ⟨k, fun i => (algebraMap (biRees A B) (MvPolynomial (Fin 2) R) (P.coeff i)).coeff
    (mu (k - i)), fun i hi => ?_, ?_⟩
  · have := (P.coeff i).2 (mu (k - i))
    rw [mu_apply_zero, mu_apply_one, ← mul_pow] at this
    exact this
  · have hk1 : (algebraMap (biRees A B) (MvPolynomial (Fin 2) R) (P.coeff k)).coeff
        (mu (k - k)) = 1 := by
      rw [hk, hPm.coeff_natDegree, Nat.sub_self, mu_zero]
      simp
    rw [hk1, one_mul] at h3
    rwa [add_comm]

end ProductOfIntegral

section Sheaf

open Scheme.IdealSheafData Pointwise

/-- The elements of `Γ(X, U)` whose `d`-th power is integral over `K^e(U)`. -/
private def secSet {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) (e : ℤ) (U : X.affineOpens) :
    Set Γ(X, U) :=
  {g | IsIntDep ((K ^ e.toNat).ideal U) (g ^ d)}

private lemma weightedSectionIdeal_eq_ofIdeals {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (e : ℤ) : weightedSectionIdeal K d e = ofIdeals fun U ↦ Ideal.span (secSet K d e U) := rfl

private lemma ideal_pow_apply {X : Scheme.{u}} (K : X.IdealSheafData) (n : ℕ)
    (U : X.affineOpens) : (K ^ n).ideal U = K.ideal U ^ n := by
  rw [Scheme.IdealSheafData.ideal_pow]; rfl

private lemma secSet_anti {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) {e f : ℤ} (hef : e ≤ f)
    (U : X.affineOpens) : secSet K d f U ⊆ secSet K d e U := by
  intro g hg
  have h1 := lowDep_of_isIntDep hg
  refine isIntDep_of_lowDep (h1.mono ?_)
  rw [ideal_pow_apply, ideal_pow_apply]
  exact Ideal.pow_le_pow_right (by omega)

private lemma secSet_mul {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) (e f : ℤ)
    (U : X.affineOpens) {g h : Γ(X, U)} (hg : g ∈ secSet K d e U) (hh : h ∈ secSet K d f U) :
    g * h ∈ secSet K d (e + f) U := by
  have h1 := (lowDep_of_isIntDep hg).mul (lowDep_of_isIntDep hh)
  rw [← mul_pow] at h1
  refine isIntDep_of_lowDep (h1.mono ?_)
  rw [ideal_pow_apply, ideal_pow_apply, ideal_pow_apply, ← pow_add]
  exact Ideal.pow_le_pow_right (by omega)

end Sheaf

/-- The ideal sheaves `J_e = weightedSectionIdeal K d e` of sections of weight `e` of `K^{1/d}`
form a decreasing multiplicative filtration of `𝒪_X` indexed by `ℤ`: `J_e * J_f ≤ J_{e+f}` for all
`e f : ℤ`, and `e ↦ J_e` is antitone. -/
@[mmp "lem_tzn1_cb_sections_filtration"]
public theorem weightedSectionIdeal_mul_le_and_antitone {X : Scheme.{u}} (K : X.IdealSheafData)
    (d : ℕ) :
    (∀ e f : ℤ, weightedSectionIdeal K d e * weightedSectionIdeal K d f ≤
      weightedSectionIdeal K d (e + f)) ∧
    Antitone (weightedSectionIdeal K d) := by
  open Scheme.IdealSheafData Pointwise in
  refine ⟨fun e f => ?_, fun e f hef => ?_⟩
  · rw [weightedSectionIdeal_eq_ofIdeals K d (e + f), le_ofIdeals_iff]
    intro U
    change (weightedSectionIdeal K d e).ideal U * (weightedSectionIdeal K d f).ideal U ≤ _
    calc (weightedSectionIdeal K d e).ideal U * (weightedSectionIdeal K d f).ideal U
        ≤ Ideal.span (secSet K d e U) * Ideal.span (secSet K d f U) :=
          Ideal.mul_mono (ideal_ofIdeals_le _ U) (ideal_ofIdeals_le _ U)
      _ = Ideal.span (secSet K d e U * secSet K d f U) := Ideal.span_mul_span' _ _
      _ ≤ Ideal.span (secSet K d (e + f) U) := by
          refine Ideal.span_mono (Set.mul_subset_iff.mpr fun g hg h hh => ?_)
          exact secSet_mul K d e f U hg hh
  · rw [weightedSectionIdeal_eq_ofIdeals K d e, le_ofIdeals_iff]
    intro U
    exact (ideal_ofIdeals_le _ U).trans (Ideal.span_mono (secSet_anti K d hef U))

end MMP

end
