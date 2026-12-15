module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.ZeroSectionBound
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionProduct

/-!
# Veronese rings of divisors of Iitaka dimension zero

Let `X` be a proper normal integral scheme over an algebraically closed field `k` and `D` an
`ℝ`-divisor on `X` with `κ(X, D) = 0`. Then there is an integer `e ≥ 1` such that the Veronese
ring `R(X, D)^(e) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊emD⌋)) t^{em}` is isomorphic, as a graded `k`-algebra,
to the polynomial ring `k[t]` graded by `deg t = 1`.

Choose `e ≥ 1` and `0 ≠ x ∈ H⁰(X, 𝒪_X(⌊eD⌋))`. For `i ≥ 1` the power `xⁱ` is a non-zero section
of `𝒪_X(⌊ieD⌋)`, a space of dimension at most one since `κ(X, D) = 0`, so it is `k xⁱ`; in
degree zero, `H⁰(X, 𝒪_X)` is a finite-dimensional domain over the algebraically closed `k`,
hence `k`. So `R(X, D)^(e) = k[x tᵉ]`, and `t ↦ x tᵉ` is the required isomorphism.

## Main results

* `Mori.RDivisor.exists_ringHom_polynomial_veronese_of_iitakaDimension_eq_zero`: if `κ(X, D) = 0`,
  then `R(X, D)^(e) ≅ k[t]` as graded `k`-algebras for some `e ≥ 1`.

## Implementation notes

* [FujinoMori2000] works over `ℂ`; here the base is any algebraically closed field `k`. Algebraic
  closedness is needed: over a field `k` with `H⁰(X, 𝒪_X) = L ≠ k` a finite extension (for
  instance `X = Spec ℂ` over `ℝ` and `D = 0`) one has `κ(X, D) = 0` but `R(X, D)^(e) = L[t]`.
* The section ring `Mori.DivisorWithCoeffs.sectionRing D` is a subring of `K(X)[t]`, graded by the
  degree in `t`. Its `e`-th Veronese ring is the set of its elements whose coefficients in degrees
  not divisible by `e` vanish, graded by `m ↦ (degree em)`. An isomorphism of graded `k`-algebras
  `k[t] ≅ R(X, D)^(e)` is recorded as an injective ring homomorphism `φ : k[t] →+* K(X)[t]` whose
  image is exactly `R(X, D)^(e)`, which sends the constant `c ∈ k` to the constant `c` (through
  `Mori.scalarsToGlobalSections`), and which sends the polynomials homogeneous of degree `m`
  exactly onto the elements homogeneous of degree `em`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

/-- The space `H⁰(X, 𝒪_X(⌊mD⌋))` of global sections, inside the rational functions. -/
private noncomputable abbrev H0 (D : RDivisor X) (m : ℕ) :=
  (m • D).roundDown.divisorialSubmodule (⊤ : X.Opens)

/-- Over an algebraically closed field `k`, if `κ(X, D) = 0` and `m > 0`, then every section of
`H⁰(X, 𝒪_X(⌊mD⌋))` is a constant of `k` times any fixed non-zero section. -/
private theorem exists_scalar_mul_eq [IsAlgClosed k] (D : RDivisor X)
    (hD : iitakaDimension f D = 0) {m : ℕ} (hm : 0 < m)
    {y z : (rationalFunctionsPresheaf X).obj (.op ⊤)} (hy : y ∈ H0 D m) (hz : z ∈ H0 D m)
    (hy0 : y ≠ 0) :
    ∃ c : k, z = algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (.op ⊤))
      (scalarsToGlobalSections k f c) * y := by
  letI : Module k (H0 D m) := Module.compHom _ (scalarsToGlobalSections k f)
  have hr : Module.rank k (H0 D m) ≤ 1 := rank_divisorialSubmodule_roundDown_le_one f D hD hm
  rw [rank_le_one_iff] at hr
  obtain ⟨v, hv⟩ := hr
  obtain ⟨a, ha⟩ := hv ⟨y, hy⟩
  obtain ⟨b, hb⟩ := hv ⟨z, hz⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hy0
    have := congrArg Subtype.val ha
    simpa using this.symm
  refine ⟨b / a, ?_⟩
  have h : (scalarsToGlobalSections k f (b / a)) • (⟨y, hy⟩ : H0 D m) = ⟨z, hz⟩ := by
    change (b / a) • (⟨y, hy⟩ : H0 D m) = ⟨z, hz⟩
    rw [← ha, smul_smul, div_mul_cancel₀ _ ha0, hb]
  have := congrArg Subtype.val h
  rw [Submodule.coe_smul, Algebra.smul_def] at this
  exact this.symm

open Polynomial in
/-- The ring homomorphism `k[t] → K[t]` sending `t` to `x tᵉ` and `c ∈ k` to `σ c`. -/
private noncomputable def veroneseHom {k K : Type*} [CommRing k] [CommRing K] (e : ℕ)
    (σ : k →+* K) (x : K) : k[X] →+* K[X] :=
  (expand K e).toRingHom.comp ((compRingHom (C x * Polynomial.X)).comp (mapRingHom σ))

open Polynomial in
private theorem veroneseHom_coeff {k K : Type*} [CommRing k] [CommRing K] {e : ℕ} (he : 0 < e)
    (σ : k →+* K) (x : K) (p : k[X]) (n : ℕ) :
    (veroneseHom e σ x p).coeff n =
      if e ∣ n then σ (p.coeff (n / e)) * x ^ (n / e) else 0 := by
  simp [veroneseHom, coeff_expand he, comp_C_mul_X_coeff]

open Polynomial in
private theorem veroneseHom_C {k K : Type*} [CommRing k] [CommRing K] (e : ℕ)
    (σ : k →+* K) (x : K) (c : k) : veroneseHom e σ x (C c) = C (σ c) := by
  simp [veroneseHom]

open Polynomial in
private theorem veroneseHom_injective {k K : Type*} [Field k] [CommRing K] [IsDomain K] {e : ℕ}
    (he : 0 < e) (σ : k →+* K) {x : K} (hx : x ≠ 0) : Function.Injective (veroneseHom e σ x) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext i
  have h := veroneseHom_coeff he σ x p (e * i)
  rw [hp, Nat.mul_div_cancel_left _ he, if_pos (dvd_mul_right _ _), coeff_zero] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · simpa using σ.injective (h.trans (map_zero σ).symm)
  · exact absurd h (pow_ne_zero _ hx)

open Polynomial in
private theorem veroneseHom_support_subset_iff {k K : Type*} [Field k] [CommRing K] [IsDomain K]
    {e : ℕ} (he : 0 < e) (σ : k →+* K) {x : K} (hx : x ≠ 0) (p : k[X]) (m : ℕ) :
    p.support ⊆ {m} ↔ (veroneseHom e σ x p).support ⊆ {e * m} := by
  have key : ∀ i, (veroneseHom e σ x p).coeff (e * i) ≠ 0 ↔ p.coeff i ≠ 0 := by
    intro i
    rw [veroneseHom_coeff he σ x, Nat.mul_div_cancel_left _ he, if_pos (dvd_mul_right _ _)]
    simp [hx]
  constructor
  · intro h n hn
    rw [mem_support_iff] at hn
    have hd : e ∣ n := by
      by_contra hd
      rw [veroneseHom_coeff he, if_neg hd] at hn
      exact hn rfl
    obtain ⟨i, rfl⟩ := hd
    have := h ((mem_support_iff).2 ((key i).1 hn))
    rw [Finset.mem_singleton] at this ⊢
    rw [this]
  · intro h i hi
    rw [mem_support_iff] at hi
    have := h ((mem_support_iff).2 ((key i).2 hi))
    rw [Finset.mem_singleton] at this ⊢
    exact Nat.eq_of_mul_eq_mul_left he this

/-- **Veronese rings of Iitaka dimension zero.** If an `ℝ`-divisor `D` on a proper normal
integral scheme `X` over an algebraically closed field `k` has `κ(X, D) = 0`, then for some
integer `e ≥ 1` the Veronese ring `R(X, D)^(e)` is isomorphic to `k[t]` as a graded `k`-algebra
(with `deg t = 1`): there is an injective ring homomorphism `φ : k[t] → K(X)[t]`, the identity on
the constants `k`, sending polynomials homogeneous of degree `m` exactly onto elements
homogeneous of degree `em`, whose image is the set of elements of `R(X, D)` supported in degrees
divisible by `e`. -/
@[mmp "lem_iit_kappa_zero_veronese"]
public theorem exists_ringHom_polynomial_veronese_of_iitakaDimension_eq_zero [IsAlgClosed k]
    [IsProper f] (D : RDivisor X) (hD : iitakaDimension f D = 0) :
    ∃ e : ℕ, 0 < e ∧
      ∃ φ : Polynomial k →+* Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤)),
        Function.Injective φ ∧
        (∀ c : k, φ (Polynomial.C c) =
          algebraMap Γ(X, ⊤) (Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤)))
            (scalarsToGlobalSections k f c)) ∧
        (∀ (p : Polynomial k) (m : ℕ), p.support ⊆ {m} ↔ (φ p).support ⊆ {e * m}) ∧
        ∀ q : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤)),
          q ∈ Set.range φ ↔
            q ∈ DivisorWithCoeffs.sectionRing D ∧ ∀ n : ℕ, ¬ e ∣ n → q.coeff n = 0 := by
  classical
  obtain ⟨e, he, hne⟩ : ∃ e : ℕ, 0 < e ∧ H0 D e ≠ ⊥ := by
    by_contra h
    push Not at h
    have hbot : iitakaDimension f D = ⊥ := by
      unfold iitakaDimension
      exact iSup_eq_bot.2 fun m => iSup_eq_bot.2 fun hm => iSup_eq_bot.2 fun hne =>
        absurd (h m hm) hne
    rw [hbot] at hD
    exact absurd hD (by simp)
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  haveI : IsDomain ((rationalFunctionsPresheaf X).obj (.op ⊤)) :=
    MulEquiv.isDomain X.functionField
      (((rationalFunctionsPresheafTopEquiv X).trans
        (rationalFunctionsEquivFunctionField X)).toMulEquiv)
  let σ : k →+* (rationalFunctionsPresheaf X).obj (.op ⊤) :=
    (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (.op ⊤))).comp
      (scalarsToGlobalSections k f)
  have hσ : ∀ c, σ c = algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (.op ⊤))
      (scalarsToGlobalSections k f c) := fun c => rfl
  have hpow : ∀ i : ℕ, x ^ i ∈ H0 D (e * i) := by
    intro i
    induction i with
    | zero =>
      have h1 : (1 : (rationalFunctionsPresheaf X).obj (.op ⊤)) ∈ H0 D 0 := by
        have := (1 : DivisorWithCoeffs.sectionRing D).2 0
        simpa using this
      simpa using h1
    | succ i ih =>
      have := DivisorWithCoeffs.mul_mem_divisorialSubmodule_roundDown_nsmul D (e * i) e ih hxmem
      rw [pow_succ, Nat.mul_succ]
      exact this
  have hpow' : ∀ i : ℕ, x ^ (i + 1) ∈ H0 D (e * i + e) := by
    intro i
    have := hpow (i + 1)
    rwa [Nat.mul_succ] at this
  have hxi : ∀ i : ℕ, x ^ i ≠ 0 := fun i => pow_ne_zero _ hx0
  refine ⟨e, he, veroneseHom e σ x, veroneseHom_injective he σ hx0, ?_, ?_, ?_⟩
  · intro c
    rw [veroneseHom_C, Polynomial.algebraMap_apply]
    rfl
  · intro p m
    exact veroneseHom_support_subset_iff he σ hx0 p m
  · intro q
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · rw [veroneseHom_coeff he]
        split_ifs with hd
        · obtain ⟨i, rfl⟩ := hd
          rw [Nat.mul_div_cancel_left _ he, hσ]
          have := Submodule.smul_mem (H0 D (e * i)) (scalarsToGlobalSections k f (p.coeff i))
            (hpow i)
          rwa [Algebra.smul_def] at this
        · exact Submodule.zero_mem _
      · rw [veroneseHom_coeff he, if_neg hn]
    · rintro ⟨hq, hv⟩
      have hc : ∀ i : ℕ, ∃ c : k, q.coeff (e * i) = σ c * x ^ i := by
        intro i
        have h1 : q.coeff (e * i) * x ∈ H0 D (e * i + e) :=
          DivisorWithCoeffs.mul_mem_divisorialSubmodule_roundDown_nsmul D (e * i) e (hq (e * i))
            hxmem
        obtain ⟨c, hc⟩ := exists_scalar_mul_eq f D hD (by omega) (hpow' i) h1 (hxi _)
        refine ⟨c, ?_⟩
        rw [← hσ, pow_succ] at hc
        exact mul_right_cancel₀ hx0 (by rw [hc]; ring)
      choose c hc using hc
      have hcoeff : ∀ i, (∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.monomial j (c j)).coeff i
          = c i := by
        intro i
        rw [Polynomial.finset_sum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · rw [Finset.mem_range, not_lt] at hi
          have h0 : q.coeff (e * i) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by nlinarith)
          have h2 := hc i
          rw [h0] at h2
          rcases mul_eq_zero.1 h2.symm with h | h
          · exact (σ.injective (h.trans (map_zero σ).symm)).symm
          · exact absurd h (hxi i)
      refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.monomial j (c j), ?_⟩
      ext n
      rw [veroneseHom_coeff he]
      split_ifs with hd
      · obtain ⟨i, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left _ he, hcoeff, hc]
      · exact (hv n hd).symm

end MMP.Mori.RDivisor
