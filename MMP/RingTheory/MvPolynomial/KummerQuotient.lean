module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import StacksFrontier.RingTheory.IntegrallyClosed.Defs

/-!
# Kummer quotients of polynomial rings

Let `A` be a commutative ring, `σ` a finite set of variables, `ζ : σ → A` and `a : σ → ℕ` with
every `a l ≥ 1`. The *Kummer quotient* `A[S_l : l ∈ σ] / (S_l^{a_l} - ζ_l)_l` is the ring of the
Kummer cover of `Spec A` obtained by extracting an `a_l`-th root of each `ζ_l`.

Sending `S^m` to `S^{m mod a} ζ^{⌊m / a⌋}` is an `A`-linear map `A[S] → A[S]` which kills the
relations and is the identity modulo them; so the Kummer quotient is free over `A` on the monomials
`S^m` with `m < a`. In particular it is nonzero, integral over `A`, and nonzero elements of a
domain `A` are nonzerodivisors in it. If `A` is a domain and every `ζ_l` lies in a prime `p` of
`A`, then exactly one prime of the quotient lies over `p`; hence a normal Kummer quotient is a
domain.

Finally, a smooth morphism `F` from an affine scheme `Y` to affine space over a field `k` is the
same as a smooth ring map `k[T] → Γ(Y, ⊤)` sending `T_i` to the pull-back of the `i`-th
coordinate; this is the form in which a smooth chart enters the Kummer construction.

## Main definitions

* `MMP.kummerIdeal ζ a`: the ideal of `MvPolynomial σ A` spanned by the `X l ^ a l - C (ζ l)`.
* `MMP.kummerReduce ζ a`: the `A`-linear reduction `S^m ↦ S^{m mod a} ζ^{⌊m / a⌋}`.

## Main results

* `MMP.kummerReduce_eq_zero_of_mem`, `MMP.mk_kummerReduce`: the reduction kills `kummerIdeal ζ a`
  and is the identity modulo it.
* `MMP.kummerIdeal_ne_top`: the Kummer quotient of a nonzero ring is nonzero.
* `MMP.isIntegral_quotient_kummerIdeal`: the Kummer quotient is integral over `A`.
* `MMP.algebraMap_mem_nonZeroDivisors_quotient_kummerIdeal`: over a domain, nonzero scalars are
  nonzerodivisors of the Kummer quotient.
* `MMP.isDomain_quotient_kummerIdeal`: a normal Kummer quotient over a domain, with every `ζ_l`
  in a common prime, is a domain.
* `MMP.exists_smooth_ringHom_of_smooth_affineSpace`: a smooth morphism from an affine scheme to
  affine space is a smooth ring map from the polynomial ring.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace MMP

section KummerIdeal

variable {A : Type*} [CommRing A] {σ : Type*} (ζ : σ → A) (a : σ → ℕ)

/-- The ideal of the Kummer relations `S_l^{a_l} = ζ_l` in `A[S_l : l ∈ σ]`. -/
noncomputable abbrev kummerIdeal : Ideal (MvPolynomial σ A) :=
  Ideal.span (Set.range fun l ↦ (X l ^ a l - C (ζ l) : MvPolynomial σ A))

/-- The class of `S_l^{a_l}` in the Kummer quotient is that of `ζ_l`. -/
private lemma mk_X_pow (l : σ) :
    Ideal.Quotient.mk (kummerIdeal ζ a) (X l ^ a l) = Ideal.Quotient.mk _ (C (ζ l)) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨l, rfl⟩)

/-- The Kummer quotient is integral over `A`: the class of `S_l` is a root of the monic
`T^{a_l} - ζ_l`. -/
theorem isIntegral_quotient_kummerIdeal (ha : ∀ l, 0 < a l) :
    Algebra.IsIntegral A (MvPolynomial σ A ⧸ kummerIdeal ζ a) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C c => exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p n hp =>
    rw [map_mul]
    refine hp.mul ⟨Polynomial.X ^ a n - Polynomial.C (ζ n),
      Polynomial.monic_X_pow_sub_C _ (ha n).ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, ← map_pow,
      mk_X_pow]
    rfl

/-- A polynomial minus its constant term lies in the ideal of the variables. -/
private lemma sub_C_constantCoeff_mem_span_X (f : MvPolynomial σ A) :
    f - C (constantCoeff f) ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ A)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p n hp =>
    rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨n, rfl⟩)

/-- If every `ζ_l` lies in `p`, a prime of the Kummer quotient over `p` contains the class of `f`
exactly when `p` contains the constant coefficient of `f`. -/
private lemma mk_mem_iff_constantCoeff_mem {p : Ideal A} (hp : ∀ l, ζ l ∈ p)
    {P : Ideal (MvPolynomial σ A ⧸ kummerIdeal ζ a)} [hP : P.IsPrime]
    (hPp : P.under A = p) (f : MvPolynomial σ A) :
    Ideal.Quotient.mk (kummerIdeal ζ a) f ∈ P ↔ constantCoeff f ∈ p := by
  subst hPp
  set π := Ideal.Quotient.mk (kummerIdeal ζ a)
  have hC (c : A) : π (C c) = algebraMap A _ c := rfl
  have hX : Ideal.span (Set.range (X : σ → MvPolynomial σ A)) ≤ P.comap π := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    refine hP.mem_of_pow_mem (a l) ?_
    rw [← map_pow, mk_X_pow, hC]
    exact hp l
  have h1 : π (f - C (constantCoeff f)) ∈ P := hX (sub_C_constantCoeff_mem_span_X f)
  rw [show π f = algebraMap A _ (constantCoeff f) + π (f - C (constantCoeff f)) by
      rw [map_sub, hC]; ring, Ideal.add_mem_iff_left _ h1]
  rfl

/-- If every `ζ_l` lies in `p`, at most one prime of the Kummer quotient lies over `p`. -/
private lemma eq_of_under_eq {p : Ideal A} (hp : ∀ l, ζ l ∈ p)
    {P P' : Ideal (MvPolynomial σ A ⧸ kummerIdeal ζ a)} [P.IsPrime] [P'.IsPrime]
    (hP : P.under A = p) (hP' : P'.under A = p) : P = P' := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mk_mem_iff_constantCoeff_mem ζ a hp hP, mk_mem_iff_constantCoeff_mem ζ a hp hP']

end KummerIdeal

section KummerReduce

variable {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] (ζ : σ → A) (a : σ → ℕ)

/-- The remainders `m_l mod a_l` of an exponent vector `m`. -/
noncomputable def kummerReduceExp (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => m l % a l

/-- The `l`-th entry of `kummerReduceExp a m` is `m l % a l`. -/
@[simp]
lemma kummerReduceExp_apply (m : σ →₀ ℕ) (l : σ) : kummerReduceExp a m l = m l % a l := rfl

/-- The `A`-linear reduction `S^m ↦ S^{m mod a} ζ^{⌊m / a⌋}` of `A[S]` modulo the Kummer
relations `S_l^{a_l} = ζ_l`. -/
noncomputable def kummerReduce : MvPolynomial σ A →ₗ[A] MvPolynomial σ A :=
  (MvPolynomial.basisMonomials σ A).constr A fun m =>
    (∏ l, ζ l ^ (m l / a l)) • monomial (kummerReduceExp a m) 1

/-- The reduction of a monomial `c S^m` is `c ζ^{⌊m / a⌋} S^{m mod a}`. -/
lemma kummerReduce_monomial (m : σ →₀ ℕ) (c : A) :
    kummerReduce ζ a (monomial m c) =
      monomial (kummerReduceExp a m) (c * ∏ l, ζ l ^ (m l / a l)) := by
  have : monomial m c = c • (MvPolynomial.basisMonomials σ A) m := by
    simp [MvPolynomial.coe_basisMonomials, smul_monomial]
  rw [this, map_smul, kummerReduce, Module.Basis.constr_basis]
  simp [smul_monomial, mul_comm]

/-- The reduction kills every multiple of a Kummer relation `S_l^{a_l} - ζ_l`. -/
private lemma kummerReduce_mul_X_pow_sub_C (ha : ∀ l, 0 < a l) (l : σ) (f : MvPolynomial σ A) :
    kummerReduce ζ a (f * (X l ^ a l - C (ζ l))) = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [mul_sub, X_pow_eq_monomial, monomial_mul, mul_one, mul_comm, C_mul_monomial, map_sub,
      kummerReduce_monomial, kummerReduce_monomial, sub_eq_zero]
    have hrem : kummerReduceExp a (u + Finsupp.single l (a l)) = kummerReduceExp a u := by
      ext j
      simp only [kummerReduceExp_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    have hdiv (j : σ) :
        (u + Finsupp.single l (a l)) j / a j = u j / a j + if l = j then 1 else 0 := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; rw [Nat.add_div_right _ (ha l)]
      · simp
    rw [hrem]
    congr 1
    simp only [hdiv, pow_add, Finset.prod_mul_distrib]
    simp [mul_assoc, mul_comm, mul_left_comm]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

/-- The reduction kills the Kummer relations. -/
theorem kummerReduce_eq_zero_of_mem (ha : ∀ l, 0 < a l) {f : MvPolynomial σ A}
    (hf : f ∈ kummerIdeal ζ a) : kummerReduce ζ a f = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  simp [map_sum, kummerReduce_mul_X_pow_sub_C ζ a ha]

/-- The reduction is the identity modulo the Kummer relations. -/
theorem mk_kummerReduce (f : MvPolynomial σ A) :
    Ideal.Quotient.mk (kummerIdeal ζ a) (kummerReduce ζ a f) = Ideal.Quotient.mk _ f := by
  set π := Ideal.Quotient.mk (kummerIdeal ζ a)
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [kummerReduce_monomial, ← mul_one c, ← C_mul_monomial, ← C_mul_monomial, mul_one,
      map_mul, map_mul, monomial_eq, monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero (X i)),
      Finsupp.prod_fintype _ _ (fun i => pow_zero (X i))]
    simp only [map_mul, map_prod, map_pow, kummerReduceExp_apply, map_one, one_mul]
    rw [← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mk_X_pow, map_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The Kummer quotient of a nonzero ring is nonzero. -/
theorem kummerIdeal_ne_top [Nontrivial A] (ha : ∀ l, 0 < a l) : kummerIdeal ζ a ≠ ⊤ := by
  intro h
  have h1 := kummerReduce_eq_zero_of_mem ζ a ha (h ▸ Submodule.mem_top : 1 ∈ kummerIdeal ζ a)
  have e0 : kummerReduceExp a 0 = 0 := by ext l; simp
  rw [← C_1, ← monomial_zero', kummerReduce_monomial, e0] at h1
  simp at h1

/-- Over a domain, a nonzero scalar kills no nonzero element of the Kummer quotient. -/
private lemma eq_zero_of_smul_eq_zero [IsDomain A] (ha : ∀ l, 0 < a l) {c : A}
    (hc : c ≠ 0) {x : MvPolynomial σ A ⧸ kummerIdeal ζ a} (hx : c • x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk (kummerIdeal ζ a) (c • f) = 0 := by
    rw [← Ideal.Quotient.mkₐ_eq_mk A, map_smul, Ideal.Quotient.mkₐ_eq_mk, hx]
  have h2 := kummerReduce_eq_zero_of_mem ζ a ha (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  rw [map_smul] at h2
  rw [← mk_kummerReduce ζ a f, (smul_eq_zero.1 h2).resolve_left hc, map_zero]

/-- Over a domain, the image of a nonzero scalar is a nonzerodivisor of the Kummer quotient. -/
theorem algebraMap_mem_nonZeroDivisors_quotient_kummerIdeal [IsDomain A] (ha : ∀ l, 0 < a l)
    {c : A} (hc : c ≠ 0) :
    algebraMap A (MvPolynomial σ A ⧸ kummerIdeal ζ a) c ∈
      nonZeroDivisors (MvPolynomial σ A ⧸ kummerIdeal ζ a) := by
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => eq_zero_of_smul_eq_zero ζ a ha hc (by rwa [Algebra.smul_def]),
    fun x hx => eq_zero_of_smul_eq_zero ζ a ha hc (by rwa [Algebra.smul_def, mul_comm])⟩

/-- Over a domain, every minimal prime of the Kummer quotient lies over `0`. -/
private lemma under_eq_bot_of_mem_minimalPrimes [IsDomain A] (ha : ∀ l, 0 < a l)
    {Q : Ideal (MvPolynomial σ A ⧸ kummerIdeal ζ a)} (hQ : Q ∈ minimalPrimes _) :
    Q.under A = ⊥ := by
  refine eq_bot_iff.2 fun c hc => Ideal.mem_bot.2 ?_
  by_contra hc0
  exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ) hc
    (algebraMap_mem_nonZeroDivisors_quotient_kummerIdeal ζ a ha hc0)

/-- **A normal Kummer quotient is a domain.** Let `A` be a domain and `p` a prime of `A`
containing every `ζ_l`. If the Kummer quotient `R` is a normal ring, it is a domain.

Every minimal prime of `R` lies over `0 ≤ p`, so by going up it lies below a prime over `p`; there
is only one such prime `P₀`. Hence the kernel of `R → R_{P₀}` lies in every minimal prime, so it
is nilpotent, hence zero as `R` is reduced, and `R` embeds into the domain `R_{P₀}`. -/
theorem isDomain_quotient_kummerIdeal [IsDomain A] (ha : ∀ l, 0 < a l) {p : Ideal A}
    [p.IsPrime] (hp : ∀ l, ζ l ∈ p) (hN : IsNormalRing (MvPolynomial σ A ⧸ kummerIdeal ζ a)) :
    IsDomain (MvPolynomial σ A ⧸ kummerIdeal ζ a) := by
  set R := MvPolynomial σ A ⧸ kummerIdeal ζ a
  haveI : Nontrivial R := Ideal.Quotient.nontrivial_iff.2 (kummerIdeal_ne_top ζ a ha)
  haveI : Algebra.IsIntegral A R := isIntegral_quotient_kummerIdeal ζ a ha
  have hinj : Function.Injective (algebraMap A R) :=
    (injective_iff_map_eq_zero _).2 fun c hc => by_contra fun hc0 => nonZeroDivisors.ne_zero
      (algebraMap_mem_nonZeroDivisors_quotient_kummerIdeal ζ a ha hc0) hc
  obtain ⟨P₀, -, hP₀, hP₀p⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) p ⊥
    ((Ideal.comap_bot_of_injective _ hinj).le.trans bot_le)
  obtain ⟨hD, -⟩ := hN.atPrime P₀ (Localization.AtPrime P₀)
  have hK : ∀ Q ∈ minimalPrimes R, RingHom.ker (algebraMap R (Localization.AtPrime P₀)) ≤ Q := by
    intro Q hQ x hx
    haveI : Q.IsPrime := hQ.1.1
    obtain ⟨P, hQP, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p Q
      ((under_eq_bot_of_mem_minimalPrimes ζ a ha hQ).trans_le bot_le)
    obtain rfl := eq_of_under_eq ζ a hp hPp hP₀p
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ x).1 hx
    exact (Ideal.IsPrime.mem_or_mem ‹_› (hm ▸ Q.zero_mem)).resolve_left fun h => m.2 (hQP h)
  have hker : RingHom.ker (algebraMap R (Localization.AtPrime P₀)) = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h1 : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.2 fun Q hQ => hK Q hQ hx
    rw [Ideal.sInf_minimalPrimes] at h1
    obtain ⟨n, hn⟩ := h1
    exact Ideal.mem_bot.2 (hN.isReduced.eq_zero x ⟨n, Ideal.mem_bot.1 hn⟩)
  exact Function.Injective.isDomain (algebraMap R (Localization.AtPrime P₀))
    ((RingHom.injective_iff_ker_eq_bot _).2 hker)

end KummerReduce

/-- A smooth morphism from an affine scheme to the affine space over `k` gives a smooth ring map
from the polynomial ring, sending the variables to the pull-backs of the coordinates. -/
theorem exists_smooth_ringHom_of_smooth_affineSpace {k : Type u} [Field k] {ι : Type u}
    [Finite ι] {Y : Scheme.{u}} [IsAffine Y] (F : Y ⟶ 𝔸(ι; Spec (.of k))) [Smooth F] :
    ∃ ψ : MvPolynomial ι k →+* Γ(Y, ⊤), ψ.Smooth ∧
      ∀ i, ψ (MvPolynomial.X i) = F.appTop (AffineSpace.coord (Spec (.of k)) i) := by
  let e : Γ(𝔸(ι; Spec (.of k)), ⊤) ≅ CommRingCat.of (MvPolynomial ι k) :=
    (Scheme.Γ.mapIso (AffineSpace.SpecIso ι (.of k)).op).symm ≪≫ Scheme.ΓSpecIso _
  have he (i : ι) : e.hom (AffineSpace.coord (Spec (.of k)) i) = MvPolynomial.X i := by
    change (Scheme.ΓSpecIso _).hom ((AffineSpace.SpecIso ι (.of k)).inv.appTop
      (AffineSpace.coord (Spec (.of k)) i)) = _
    rw [AffineSpace.SpecIso_inv_appTop_coord]
    exact (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι k))).inv_hom_id_apply _
  refine ⟨F.appTop.hom.comp e.inv.hom, ?_, fun i => ?_⟩
  · exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso e.inv))
      (HasRingHomProperty.appTop @Smooth F inferInstance)
  · change F.appTop.hom (e.inv.hom (MvPolynomial.X i)) = _
    rw [← he i]
    erw [e.hom_inv_id_apply]

end MMP
