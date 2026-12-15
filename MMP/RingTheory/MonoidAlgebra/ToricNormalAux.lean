module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_affine_toric_normal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_affine_toric_normal` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_affine_toric_normal


section Filtration

variable {k G : Type*} [CommRing k] [AddCommGroup G]

/-- The additive subgroup of `k[G]` of elements supported on `{x | p ≤ ℓ x}`. -/
def filt (ℓ : G →+ ℤ) (p : ℤ) : AddSubgroup (AddMonoidAlgebra k G) where
  carrier := {a | ∀ x, ℓ x < p → a.coeff x = 0}
  zero_mem' := fun x _ => by simp
  add_mem' := fun {a b} ha hb x hx => by
    rw [AddMonoidAlgebra.coeff_add]
    simp [ha x hx, hb x hx]
  neg_mem' := fun {a} ha x hx => by
    rw [AddMonoidAlgebra.coeff_neg]
    simp [ha x hx]

lemma mem_filt {ℓ : G →+ ℤ} {p : ℤ} {a : AddMonoidAlgebra k G} :
    a ∈ filt ℓ p ↔ ∀ x, ℓ x < p → a.coeff x = 0 := Iff.rfl

lemma filt_mono (ℓ : G →+ ℤ) {p q : ℤ} (h : q ≤ p) {a : AddMonoidAlgebra k G}
    (ha : a ∈ filt ℓ p) : a ∈ filt ℓ q :=
  fun x hx => ha x (lt_of_lt_of_le hx h)

lemma exists_of_coeff_mul_ne_zero (a b : AddMonoidAlgebra k G) {x : G}
    (h : (a * b).coeff x ≠ 0) :
    ∃ y, a.coeff y ≠ 0 ∧ ∃ z, b.coeff z ≠ 0 ∧ y + z = x := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz => ?_
  have hy' : a.coeff y ≠ 0 := Finsupp.mem_support_iff.1 hy
  have hz' : b.coeff z ≠ 0 := Finsupp.mem_support_iff.1 hz
  exact if_neg (fun hyz => hcon y hy' z hz' hyz)

lemma mul_mem_filt (ℓ : G →+ ℤ) {p q : ℤ} {a b : AddMonoidAlgebra k G}
    (ha : a ∈ filt ℓ p) (hb : b ∈ filt ℓ q) : a * b ∈ filt ℓ (p + q) := by
  intro x hx
  by_contra hne
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_of_coeff_mul_ne_zero a b hne
  have h1 : p ≤ ℓ y := by
    by_contra h; exact hy (ha y (not_le.1 h))
  have h2 : q ≤ ℓ z := by
    by_contra h; exact hz (hb z (not_le.1 h))
  rw [map_add] at hx
  omega

lemma one_mem_filt (ℓ : G →+ ℤ) : (1 : AddMonoidAlgebra k G) ∈ filt ℓ 0 := by
  intro x hx
  by_contra hne
  have : x = 0 := by
    by_contra hx0
    apply hne
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply, Ne.symm hx0]
  subst this
  simp at hx

lemma pow_mem_filt (ℓ : G →+ ℤ) {p : ℤ} {a : AddMonoidAlgebra k G}
    (ha : a ∈ filt ℓ p) (n : ℕ) : a ^ n ∈ filt ℓ (n * p) := by
  induction n with
  | zero => simpa using one_mem_filt ℓ
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_filt ℓ ih ha
    refine filt_mono ℓ (le_of_eq ?_) this
    push_cast; ring

/-- If `s ∈ k[G]` satisfies a monic equation whose lower coefficients are supported on
`{ℓ ≥ 0}`, then `s` is itself supported on `{ℓ ≥ 0}`: otherwise the lowest `ℓ`-homogeneous
component of `sⁿ` could not be cancelled. -/
lemma coeff_eq_zero_of_integral_equation [IsDomain (AddMonoidAlgebra k G)]
    (ℓ : G →+ ℤ) (s : AddMonoidAlgebra k G) (n : ℕ) (c : ℕ → AddMonoidAlgebra k G)
    (hc : ∀ i, c i ∈ filt ℓ 0)
    (h : s ^ n + ∑ i ∈ Finset.range n, c i * s ^ i = 0) :
    ∀ x, ℓ x < 0 → s.coeff x = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hsx0⟩ := hcon
  have hmem : x0 ∈ s.coeff.support := Finsupp.mem_support_iff.2 hsx0
  obtain ⟨xm, hxm, hmin⟩ := Finset.exists_min_image s.coeff.support ℓ ⟨x0, hmem⟩
  set m := ℓ xm with hm
  have hmneg : m < 0 := lt_of_le_of_lt (hmin x0 hmem) hx0
  have hsm : s ∈ filt ℓ m := fun x hx => by
    by_contra hne
    exact absurd (hmin x (Finsupp.mem_support_iff.2 hne)) (not_le.2 hx)
  let t : AddMonoidAlgebra k G :=
    AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun x => ℓ x = m) s.coeff)
  have ht_coeff : ∀ x, t.coeff x = if ℓ x = m then s.coeff x else 0 := fun x => by
    simp [t, Finsupp.filter_apply]
  have ht_ge : t ∈ filt ℓ m := fun x hx => by
    rw [ht_coeff]; simp [hx.ne]
  have ht_le : t ∈ filt (-ℓ) (-m) := fun x hx => by
    rw [ht_coeff]
    simp only [AddMonoidHom.neg_apply] at hx
    simp [(show ℓ x ≠ m from by omega)]
  have hts : s - t ∈ filt ℓ (m + 1) := fun x hx => by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ht_coeff]
    by_cases h : ℓ x = m
    · simp [h]
    · simp only [h, if_false, sub_zero]
      exact hsm x (by omega)
  have ht0 : t ≠ 0 := by
    intro h0
    have h1 := ht_coeff xm
    rw [h0, if_pos rfl] at h1
    exact (Finsupp.mem_support_iff.1 hxm) (by simpa using h1.symm)
  have hpow : ∀ j : ℕ, s ^ j - t ^ j ∈ filt ℓ (j * m + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : s ^ (j + 1) - t ^ (j + 1) = s * (s ^ j - t ^ j) + (s - t) * t ^ j := by
        rw [pow_succ, pow_succ]; ring
      rw [e]
      refine add_mem (filt_mono ℓ (le_of_eq ?_) (mul_mem_filt ℓ hsm ih))
        (filt_mono ℓ (le_of_eq ?_) (mul_mem_filt ℓ hts (pow_mem_filt ℓ ht_ge j)))
      · push_cast; ring
      · push_cast; ring
  have hsn : s ^ n ∈ filt ℓ (n * m + 1) := by
    have e : s ^ n = -∑ i ∈ Finset.range n, c i * s ^ i := by
      rw [eq_neg_iff_add_eq_zero]; exact h
    rw [e]
    refine neg_mem (sum_mem fun i hi => ?_)
    have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    refine filt_mono ℓ ?_ (mul_mem_filt ℓ (hc i) (pow_mem_filt ℓ hsm i))
    nlinarith
  have htn : t ^ n ∈ filt ℓ (n * m + 1) := by
    have e : t ^ n = s ^ n - (s ^ n - t ^ n) := by ring
    rw [e]; exact sub_mem hsn (hpow n)
  have htn' : t ^ n ∈ filt (-ℓ) (-(n * m)) :=
    filt_mono (-ℓ) (le_of_eq (by ring)) (pow_mem_filt (-ℓ) ht_le n)
  have htn0 : t ^ n = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    by_cases hx : ℓ x < n * m + 1
    · exact htn x hx
    · have := htn' x (by simp only [AddMonoidHom.neg_apply]; omega)
      simpa using this
  exact ht0 (IsReduced.eq_zero t ⟨n, htn0⟩)

/-- If a submonoid `ψ(Q)` of `G` is cut out by finitely many nonnegativity conditions, an element
of `k[G]` which is integral over `k[Q]` lies in `k[Q]`. -/
lemma exists_mapDomainRingHom_eq_of_eval₂_eq_zero [IsDomain (AddMonoidAlgebra k G)]
    {Q : Type*} [AddCommMonoid Q] (ψ : Q →+ G) (hψ : Function.Injective ψ)
    (F : Finset (G →+ ℤ)) (hF : Set.range ψ = {x | ∀ ℓ ∈ F, 0 ≤ ℓ x})
    (p : Polynomial (AddMonoidAlgebra k Q)) (hp : p.Monic) (s : AddMonoidAlgebra k G)
    (hs : p.eval₂ (AddMonoidAlgebra.mapDomainRingHom k ψ) s = 0) :
    ∃ r, AddMonoidAlgebra.mapDomainRingHom k ψ r = s := by
  classical
  have hsupp : ∀ x, s.coeff x ≠ 0 → x ∈ Set.range ψ := by
    intro x hx
    rw [hF]
    intro ℓ hℓ
    by_contra hneg
    have hneg' : ℓ x < 0 := not_le.1 hneg
    refine hx (coeff_eq_zero_of_integral_equation ℓ s p.natDegree
      (fun i => AddMonoidAlgebra.mapDomainRingHom k ψ (p.coeff i)) ?_ ?_ x hneg')
    · intro i y hy
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
      refine Finsupp.mapDomain_notin_range _ _ ?_
      rw [hF]
      intro hy'
      exact absurd (hy' ℓ hℓ) (not_le.2 hy)
    · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
        one_mul] at hs
      rw [← hs]; ring
  refine ⟨AddMonoidAlgebra.comapDomain ψ hψ s, ?_⟩
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  refine AddMonoidAlgebra.mapDomain_comapDomain (fun x hx => hsupp x ?_) hψ
  exact Finsupp.mem_support_iff.1 hx

end Filtration

section Localization

/-- If `ψ : N → G` is an injective homomorphism into a group such that every element of `G` is
`ψ q - n • ψ q₀`, then `k[G]` is the localization of `k[N]` at the monomial `χ^{q₀}`. -/
lemma isLocalization_away_of_mapDomain {k : Type*} [CommRing k] {N G : Type*}
    [AddCommMonoid N] [AddCommGroup G] (ψ : N →+ G) (hψ : Function.Injective ψ) (q₀ : N)
    (H2 : ∀ x : G, ∃ (q : N) (n : ℕ), x = ψ q - n • ψ q₀)
    [Algebra (AddMonoidAlgebra k N) (AddMonoidAlgebra k G)]
    (halg : ∀ a, algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G) a =
      AddMonoidAlgebra.mapDomain ψ a) :
    IsLocalization.Away (AddMonoidAlgebra.of' k N q₀) (AddMonoidAlgebra k G) := by
  classical
  have hxu : IsUnit (algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G)
      (AddMonoidAlgebra.of' k N q₀)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(ψ q₀)) 1) ?_
    rw [halg, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.of' k N q₀) ^ n =
      AddMonoidAlgebra.single (n • q₀) 1 := by
    intro n
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow]
    simp
  have hφs : ∀ n : ℕ, AddMonoidAlgebra.mapDomain ψ
      (AddMonoidAlgebra.single (n • q₀) (1 : k)) =
      AddMonoidAlgebra.single (n • ψ q₀) 1 := by
    intro n
    rw [AddMonoidAlgebra.mapDomain_single, map_nsmul]
  have hmul : ∀ (a : AddMonoidAlgebra k N) (n : ℕ),
      AddMonoidAlgebra.mapDomain ψ (a * AddMonoidAlgebra.single (n • q₀) 1) =
      AddMonoidAlgebra.mapDomain ψ a * AddMonoidAlgebra.single (n • ψ q₀) 1 := by
    intro a n
    have := map_mul (algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G)) a
      (AddMonoidAlgebra.single (n • q₀) 1)
    rwa [halg, halg, halg, hφs] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    show IsUnit (algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G)
      ((AddMonoidAlgebra.of' k N q₀) ^ n))
    rw [map_pow]
    exact hxu.pow n
  · intro z
    have key : ∀ z : AddMonoidAlgebra k G, ∃ n : ℕ, ∃ a : AddMonoidAlgebra k N,
        z * AddMonoidAlgebra.single (n • ψ q₀) 1 = AddMonoidAlgebra.mapDomain ψ a := by
      intro z
      refine AddMonoidAlgebra.induction_on (motive := fun z => ∃ n : ℕ,
        ∃ a : AddMonoidAlgebra k N, z * AddMonoidAlgebra.single (n • ψ q₀) 1 =
        AddMonoidAlgebra.mapDomain ψ a) z ?_ ?_ ?_
      · intro m
        obtain ⟨q, n, hqn⟩ := H2 m
        refine ⟨n, AddMonoidAlgebra.single q 1, ?_⟩
        rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, toAdd_ofAdd, hqn,
          AddMonoidAlgebra.mapDomain_single]
        simp
      · intro f g hf hg
        obtain ⟨n₁, a₁, h₁⟩ := hf
        obtain ⟨n₂, a₂, h₂⟩ := hg
        refine ⟨n₁ + n₂, a₁ * AddMonoidAlgebra.single (n₂ • q₀) 1 +
          a₂ * AddMonoidAlgebra.single (n₁ • q₀) 1, ?_⟩
        rw [AddMonoidAlgebra.mapDomain_add, hmul, hmul, ← h₁, ← h₂]
        simp only [add_mul, mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, add_smul]
        rw [add_comm (n₂ • _) (n₁ • _)]
      · intro r f hf
        obtain ⟨n, a, ha⟩ := hf
        refine ⟨n, r • a, ?_⟩
        rw [smul_mul_assoc, ha, AddMonoidAlgebra.mapDomain_vadd]
    obtain ⟨n, a, ha⟩ := key z
    refine ⟨(a, ⟨_, n, rfl⟩), ?_⟩
    show z * algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G)
        ((AddMonoidAlgebra.of' k N q₀) ^ n) =
      algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k G) a
    rw [hpow, halg, halg, hφs, ha]
  · intro a b hab
    refine ⟨1, ?_⟩
    rw [halg, halg] at hab
    have : a = b := by
      refine AddMonoidAlgebra.ext ?_
      have := congrArg AddMonoidAlgebra.coeff hab
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain] at this
      exact Finsupp.mapDomain_injective hψ this
    rw [this]

/-- The group algebra of a free finitely generated abelian group is a normal domain: it is a
localization of a polynomial ring at the product of the variables. -/
lemma isDomain_and_isIntegrallyClosed_of_basis {k : Type*} [Field k] {ι G : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] (b : Module.Basis ι ℤ G) :
    IsDomain (AddMonoidAlgebra k G) ∧ IsIntegrallyClosed (AddMonoidAlgebra k G) := by
  classical
  let ψ' : (ι →₀ ℕ) →+ (ι →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  let ψ : (ι →₀ ℕ) →+ G := (b.repr.symm : (ι →₀ ℤ) →ₗ[ℤ] G).toAddMonoidHom.comp ψ'
  have hψ' : Function.Injective ψ' :=
    Finsupp.mapRange_injective _ (by simp) Nat.cast_injective
  have hψ : Function.Injective ψ := b.repr.symm.injective.comp hψ'
  let q₀ : ι →₀ ℕ := ∑ i, Finsupp.single i 1
  have hq₀ : ∀ i, q₀ i = 1 := by
    intro i
    simp [q₀, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hψ'q₀ : ∀ i, ψ' q₀ i = 1 := by
    intro i; simp [ψ', hq₀]
  have H2 : ∀ x : G, ∃ (q : ι →₀ ℕ) (n : ℕ), x = ψ q - n • ψ q₀ := by
    intro x
    set v : ι →₀ ℤ := b.repr x with hv
    set m : ℕ := ∑ i, (v i).natAbs with hm
    have hvm : ∀ i, 0 ≤ v i + m := by
      intro i
      have : (v i).natAbs ≤ m := Finset.single_le_sum (f := fun i => (v i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i + m).toNat), m, ?_⟩
    have h1 : ψ' (Finsupp.equivFunOnFinite.symm (fun i => (v i + m).toNat)) = v + m • ψ' q₀ := by
      ext i
      simp [ψ', hq₀, Int.toNat_of_nonneg (hvm i)]
    have h2 : ψ (Finsupp.equivFunOnFinite.symm (fun i => (v i + m).toNat)) = x + m • ψ q₀ := by
      show b.repr.symm (ψ' _) = x + m • b.repr.symm (ψ' q₀)
      rw [h1, map_add, map_nsmul, hv, LinearEquiv.symm_apply_apply]
    rw [h2]; abel
  letI : Algebra (AddMonoidAlgebra k (ι →₀ ℕ)) (AddMonoidAlgebra k G) :=
    (AddMonoidAlgebra.mapDomainRingHom k ψ).toAlgebra
  have hloc : IsLocalization.Away (AddMonoidAlgebra.of' k (ι →₀ ℕ) q₀) (AddMonoidAlgebra k G) :=
    isLocalization_away_of_mapDomain ψ hψ q₀ H2 (fun a => rfl)
  haveI : IsDomain (AddMonoidAlgebra k (ι →₀ ℕ)) := inferInstanceAs (IsDomain (MvPolynomial ι k))
  haveI : IsIntegrallyClosed (AddMonoidAlgebra k (ι →₀ ℕ)) :=
    inferInstanceAs (IsIntegrallyClosed (MvPolynomial ι k))
  have hne : AddMonoidAlgebra.of' k (ι →₀ ℕ) q₀ ≠ 0 := by
    intro h
    have := congrArg (fun a => a.coeff q₀) h
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single] at this
  have hM : Submonoid.powers (AddMonoidAlgebra.of' k (ι →₀ ℕ) q₀) ≤
      nonZeroDivisors (AddMonoidAlgebra k (ι →₀ ℕ)) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hne
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (AddMonoidAlgebra k G) hM,
    isIntegrallyClosed_of_isLocalization (AddMonoidAlgebra k G) _ hM⟩

end Localization

/-- A domain with an injective ring homomorphism into an integrally closed domain, such that every
element of the target integral over the source lies in its image, is integrally closed. -/
lemma isIntegrallyClosed_of_injective_hom {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] (φ : R →+* S) (hφ : Function.Injective φ)
    (H : ∀ p : Polynomial R, p.Monic → ∀ s : S, p.eval₂ φ s = 0 → ∃ r, φ r = s) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨p, hpm, hpz⟩ := hz
  have hinj : Function.Injective ((algebraMap S (FractionRing S)).comp φ) :=
    (IsFractionRing.injective _ _).comp hφ
  obtain ⟨L, hLc⟩ : ∃ L : FractionRing R →+* FractionRing S,
      ∀ r, L (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (φ r) :=
    ⟨IsFractionRing.lift hinj, IsFractionRing.lift_algebraMap hinj⟩
  have hLcomp : L.comp (algebraMap R (FractionRing R)) = (algebraMap S (FractionRing S)).comp φ :=
    RingHom.ext hLc
  have h1 : Polynomial.eval₂ ((algebraMap S (FractionRing S)).comp φ) (L z) p = 0 := by
    have := congrArg L hpz
    rw [Polynomial.hom_eval₂, hLcomp, map_zero] at this
    exact this
  have hint : IsIntegral S (L z) :=
    ⟨p.map φ, hpm.map φ, by rw [Polynomial.eval₂_map]; exact h1⟩
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hseq : p.eval₂ φ s = 0 := by
    refine IsFractionRing.injective S (FractionRing S) ?_
    rw [← hs] at h1
    rw [map_zero, Polynomial.hom_eval₂]
    exact h1
  obtain ⟨r, hr⟩ := H p hpm s hseq
  refine ⟨r, L.injective ?_⟩
  rw [hLc, hr, hs]

end Helpers_lem_tzn1_affine_toric_normal
