module
public import MMP.AlgebraicGeometry.Resolution.SmoothCentreBlowup
public import MMP.RingTheory.ReflexiveNormalDomain
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.RingTheory.LocalRing.FlatLocalFaithfullyFlat

/-!
# Étale descent of the Cartier property

Let `g : W ⟶ X` be an étale morphism of locally Noetherian normal schemes, `z` a point of `W`
and `D` a Weil divisor on `X`. Suppose that near `z` the pullback of `D` is principal, in the
sense that there are an open neighbourhood `W₀` of `z` and a unit `ρ` of `K(W)` with
`v_{Γ'}(ρ) = coeff_Γ D` for every prime divisor `Γ'` of `W` meeting `W₀`, where `Γ` is the prime
divisor of `X` whose generic point is `g η_{Γ'}`. Then `D` is Cartier near `g z`: it has a local
equation on an open neighbourhood of `g z`.

The proof passes to the flat local homomorphism `A = 𝒪_{X,g z} → B = 𝒪_{W,z}` of Noetherian
normal local domains. The module `M = {φ | v_Γ(φ) ≥ -coeff_Γ D for all Γ ∋ g z}` is a reflexive
`A`-module of rank one, its base change `MB` agrees with `ρ⁻¹ B` at every height-one prime of `B`,
hence equals it, and faithfully flat descent makes `M` free; a generator of `M` gives the local
equation.

## Main results

* `Divisor.exists_isLocalEquation_of_etale`: étale descent of the Cartier property.

## Implementation notes

[KollarMori] states this for an étale morphism of normal varieties. The argument uses only that
`X` and `W` are locally Noetherian and normal, so the statement is made in that generality; a
normal variety over a field is such a scheme. "Cartier on an open neighbourhood of `g z`" is
expressed by a single local equation (`Divisor.IsLocalEquation`) on an open neighbourhood of `g z`,
which is equivalent.

The commutative algebra is done for the local rings `A`, `B` and their fraction fields: the
height-one primes of `A` carry orders of vanishing, and the module `M` is a finite reflexive
rank-one submodule of `Frac A` by Hartogs' theorem for the Noetherian normal domain `A`.
Along the height-one primes the stalk map is unramified, which is what identifies the orders on
`A` and `B`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

universe u

open AlgebraicGeometry

namespace MMP.Mori.Divisor

section EtaleCartierHelpers

open IsLocalRing
open scoped WithZero

namespace EtaleCartierCore

/-- The height-one primes of a ring. -/
private abbrev HtOne (R : Type*) [CommRing R] := {p : Ideal R // p.IsPrime ∧ p.height = 1}

/-- Orders of vanishing along the height-one primes of a Noetherian normal domain `R`, on a
field of fractions `K`: a valuation-like function `ord p : K → ℤ` (junk at `0`) with the
properties of the normalized valuation of the discrete valuation ring `R_p`. -/
private structure OrdData (R K : Type*) [CommRing R] [Field K] [Algebra R K] where
  ord : HtOne R → K → ℤ
  ord_mul : ∀ p x y, x ≠ 0 → y ≠ 0 → ord p (x * y) = ord p x + ord p y
  ord_add : ∀ p x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ord p x) (ord p y) ≤ ord p (x + y)
  ord_nonneg : ∀ p (a : R), a ≠ 0 → 0 ≤ ord p (algebraMap R K a)
  ord_eq_zero_iff : ∀ p (a : R), a ≠ 0 → (ord p (algebraMap R K a) = 0 ↔ a ∉ p.1)
  exists_unif : ∀ p, ∃ t : K, t ≠ 0 ∧ ord p t = 1
  exists_loc : ∀ p (φ : K), φ ≠ 0 → 0 ≤ ord p φ →
    ∃ e ∉ p.1, ∃ b : R, φ * algebraMap R K e = algebraMap R K b

namespace OrdData

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (O : OrdData R K)

private theorem ord_one (p : HtOne R) : O.ord p 1 = 0 := by
  have := O.ord_mul p 1 1 one_ne_zero one_ne_zero
  simp at this
  omega

private theorem ord_inv (p : HtOne R) {x : K} (hx : x ≠ 0) : O.ord p x⁻¹ = - O.ord p x := by
  have := O.ord_mul p x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, O.ord_one] at this
  omega

private theorem ord_zpow (p : HtOne R) {x : K} (hx : x ≠ 0) (n : ℤ) :
    O.ord p (x ^ n) = n * O.ord p x := by
  induction n using Int.induction_on with
  | zero => simp [O.ord_one]
  | succ n ih =>
    rw [zpow_add₀ hx, zpow_one, O.ord_mul p _ _ (zpow_ne_zero _ hx) hx, ih]; ring
  | pred n ih =>
    rw [zpow_sub₀ hx, zpow_one, div_eq_mul_inv,
      O.ord_mul p _ _ (zpow_ne_zero _ hx) (inv_ne_zero hx), ih, O.ord_inv p hx]; ring

private theorem ord_pow (p : HtOne R) {x : K} (hx : x ≠ 0) (n : ℕ) :
    O.ord p (x ^ n) = n * O.ord p x := by
  simpa using O.ord_zpow p hx n

private theorem ord_pos_of_mem (p : HtOne R) {a : R} (ha : a ≠ 0) (hap : a ∈ p.1) :
    1 ≤ O.ord p (algebraMap R K a) := by
  have h1 := O.ord_nonneg p a ha
  have h2 : O.ord p (algebraMap R K a) ≠ 0 := fun h => ((O.ord_eq_zero_iff p a ha).mp h) hap
  omega

private theorem ord_eq_zero_of_not_mem (p : HtOne R) {a : R} (ha : a ∉ p.1) :
    O.ord p (algebraMap R K a) = 0 := by
  have : a ≠ 0 := fun h => ha (h ▸ p.1.zero_mem)
  exact (O.ord_eq_zero_iff p a this).mpr ha

end OrdData

private theorem HtOne.eq_of_le {R : Type*} [CommRing R] [IsDomain R] {p : HtOne R} {P : Ideal R}
    [P.IsPrime] (hP : P ≠ ⊥) (h : P ≤ p.1) : P = p.1 := by
  by_contra hne
  have hlt : P < p.1 := lt_of_le_of_ne h hne
  haveI : p.1.IsPrime := p.2.1
  haveI : p.1.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [p.2.2]; simp))
  have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  rw [p.2.2, ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
  exact hP h1

private theorem HtOne.ne_bot {R : Type*} [CommRing R] [IsDomain R] (p : HtOne R) : p.1 ≠ ⊥ := by
  intro h
  have := p.2.2
  rw [h, Ideal.height_bot] at this
  exact absurd this (by simp)

private theorem HtOne.not_le_of_ne {R : Type*} [CommRing R] [IsDomain R] {p q : HtOne R}
    (h : p ≠ q) : ¬ p.1 ≤ q.1 := by
  intro hle
  haveI : p.1.IsPrime := p.2.1
  exact h (Subtype.ext (HtOne.eq_of_le p.ne_bot hle))

/-- A nonzero submodule of a fraction field is its localization at the nonzero divisors. -/
private theorem isLocalizedModule_subtype {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (N : Submodule R K) (hne : ∃ m ∈ N, m ≠ 0) :
    IsLocalizedModule (nonZeroDivisors R) N.subtype where
  map_units := by
    rintro ⟨s, hs⟩
    have hs0 : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      simpa [Algebra.smul_def, hs0] using hxy
    · intro y
      exact ⟨(algebraMap R K s)⁻¹ * y, by simp [Algebra.smul_def, hs0]⟩
  surj := by
    intro k
    obtain ⟨m, hm, hm0⟩ := hne
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (k / m)
    refine ⟨(⟨algebraMap R K a * m, ?_⟩, ⟨b, hb⟩), ?_⟩
    · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hm
    · have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      change b • k = algebraMap R K a * m
      have hk : k = algebraMap R K a / algebraMap R K b * m := by
        rw [hab]; field_simp
      rw [Algebra.smul_def, hk]
      field_simp
  exists_of_eq := by
    intro x y h
    exact ⟨1, by simp [Subtype.ext h]⟩

namespace OrdData

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (O : OrdData R K)

section Noeth

variable [IsDomain R] [IsNoetherianRing R] [IsFractionRing R K]

private theorem finite_mem (a : R) (ha : a ≠ 0) : {p : HtOne R | a ∈ p.1}.Finite := by
  have hfin := (Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing
  refine Set.Finite.of_injOn (f := fun p : HtOne R => p.1) (t := (Ideal.span {a}).minimalPrimes)
    (fun p hp => ?_) (fun p _ q _ h => Subtype.ext h) hfin
  have hp : (Ideal.span {a}) ≤ p.1 := (Ideal.span_singleton_le_iff_mem _).mpr hp
  haveI : p.1.IsPrime := p.2.1
  refine ⟨⟨p.2.1, hp⟩, fun P ⟨hP, haP⟩ hPp => ?_⟩
  haveI := hP
  have hne : P ≠ ⊥ := fun h => ha (by
    have := haP (Ideal.mem_span_singleton_self a)
    rwa [h, Ideal.mem_bot] at this)
  exact (HtOne.eq_of_le hne hPp).symm.le

private theorem finite_ord_ne_zero {φ : K} (hφ : φ ≠ 0) :
    {p : HtOne R | O.ord p φ ≠ 0}.Finite := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) φ
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact hφ hab.symm
  have hb0' : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have ha0' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  refine ((finite_mem a ha0).union (finite_mem b hb0)).subset fun p hp => ?_
  have : O.ord p φ = O.ord p (algebraMap R K a) - O.ord p (algebraMap R K b) := by
    rw [← hab, div_eq_mul_inv, O.ord_mul p _ _ ha0' (inv_ne_zero hb0'), O.ord_inv p hb0']
    ring
  by_contra hcon
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hcon
  apply hp
  rw [this, O.ord_eq_zero_of_not_mem p hcon.1, O.ord_eq_zero_of_not_mem p hcon.2]
  rfl

/-- Prime avoidance: an element outside a prime `S` of large order along finitely many height-one
primes not contained in `S`. -/
private theorem exists_ord_ge (S : Ideal R) [S.IsPrime] (F : Finset (HtOne R))
    (hF : ∀ p ∈ F, ¬ p.1 ≤ S) (e : HtOne R → ℤ) :
    ∃ a : R, a ∉ S ∧ ∀ p ∈ F, e p ≤ O.ord p (algebraMap R K a) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h => (Ideal.IsPrime.ne_top ‹S.IsPrime›) ((Ideal.eq_top_iff_one _).mpr h),
      by simp⟩
  | insert p F hpF ih =>
    obtain ⟨a, haS, ha⟩ := ih fun q hq => hF q (Finset.mem_insert_of_mem hq)
    obtain ⟨b, hbp, hbS⟩ := Set.not_subset.mp (hF p (Finset.mem_insert_self _ _))
    have hb0 : b ≠ 0 := fun h => hbS (h ▸ S.zero_mem)
    have ha0 : a ≠ 0 := fun h => haS (h ▸ S.zero_mem)
    have hb1 := O.ord_pos_of_mem p hb0 hbp
    refine ⟨a * b ^ (e p).toNat, fun h => ?_, ?_⟩
    · rcases (Ideal.IsPrime.mem_or_mem ‹S.IsPrime› h) with h | h
      · exact haS h
      · exact hbS (Ideal.IsPrime.mem_of_pow_mem ‹S.IsPrime› _ h)
    · intro q hq
      have hbn : b ^ (e p).toNat ≠ 0 := pow_ne_zero _ hb0
      have hbn' : algebraMap R K (b ^ (e p).toNat) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hbn
      have ha' : algebraMap R K a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
      rw [map_mul, O.ord_mul q _ _ ha' hbn']
      have hnn := O.ord_nonneg q (b ^ (e p).toNat) hbn
      rcases Finset.mem_insert.mp hq with rfl | hq
      · have h0 := O.ord_nonneg q a ha0
        rw [map_pow, O.ord_pow q ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0)]
        have : (0:ℤ) ≤ (e q).toNat := Int.natCast_nonneg _
        have h3 : e q ≤ ((e q).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
      · have := ha q hq
        omega

/-- Algebraic Hartogs: an element of `K` of nonnegative order at every height-one prime lies in
`R`. -/
private theorem exists_algebraMap_eq [IsIntegrallyClosed R] {z : K}
    (h : z ≠ 0 → ∀ p, 0 ≤ O.ord p z) : ∃ r : R, algebraMap R K r = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hbot := MMP.Threefold.iInf_localization_height_eq_one_eq_bot (A := R) K
  have hx : z ∈ (⊥ : Subalgebra R K) := by
    rw [← hbot]
    simp only [Algebra.mem_iInf]
    intro p hp
    obtain ⟨s, hs, b, hb⟩ := O.exists_loc ⟨p.asIdeal, p.isPrime, hp⟩ z hz (h hz _)
    have hs' : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ p.asIdeal.zero_mem))
    exact ⟨b, s, hs, by rw [← div_eq_mul_inv]; exact (eq_div_iff hs').mpr hb⟩
  exact Algebra.mem_bot.mp hx

/-- The `R`-submodule of `K` of rational functions with `ord_p ≥ -d p` for every height-one
prime `p`. -/
private def mod (d : HtOne R → ℤ) : Submodule R K where
  carrier := {φ | φ ≠ 0 → ∀ p, -d p ≤ O.ord p φ}
  zero_mem' := fun h => absurd rfl h
  add_mem' := by
    intro φ ψ hφ hψ hne p
    by_cases h1 : φ = 0
    · subst h1; rw [zero_add] at hne ⊢; exact hψ hne p
    by_cases h2 : ψ = 0
    · subst h2; rw [add_zero] at hne ⊢; exact hφ hne p
    exact (le_min (hφ h1 p) (hψ h2 p)).trans (O.ord_add p φ ψ h1 h2 hne)
  smul_mem' := by
    intro a φ hφ hne p
    have hφ0 : φ ≠ 0 := fun h => hne (by simp [h])
    have ha : a ≠ 0 := fun h => hne (by simp [h])
    rw [Algebra.smul_def] at hne ⊢
    have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
    rw [O.ord_mul p _ _ ha' hφ0]
    have := O.ord_nonneg p a ha
    have := hφ hφ0 p
    omega

private theorem exists_clear [IsIntegrallyClosed R] {d : HtOne R → ℤ}
    (hd : {p | d p ≠ 0}.Finite) :
    ∃ a : R, a ≠ 0 ∧ ∀ φ ∈ O.mod d, ∃ r : R, algebraMap R K a * φ = algebraMap R K r := by
  classical
  obtain ⟨a, haS, ha⟩ := O.exists_ord_ge (⊥ : Ideal R) hd.toFinset
    (fun p _ => fun h => p.ne_bot (le_bot_iff.mp h)) d
  have ha0 : a ≠ 0 := fun h => haS (h ▸ Submodule.zero_mem _)
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  have hall : ∀ p, d p ≤ O.ord p (algebraMap R K a) := by
    intro p
    by_cases hp : d p = 0
    · rw [hp]; exact O.ord_nonneg p a ha0
    · exact ha p (by simpa using hp)
  refine ⟨a, ha0, fun φ hφ => ?_⟩
  obtain ⟨r, hr⟩ := O.exists_algebraMap_eq (z := algebraMap R K a * φ) (fun hne p => by
    have hφ0 : φ ≠ 0 := fun h => hne (by simp [h])
    rw [O.ord_mul p _ _ ha' hφ0]
    have := hall p
    have := hφ hφ0 p
    omega)
  exact ⟨r, hr.symm⟩

private theorem finite_mod [IsIntegrallyClosed R] {d : HtOne R → ℤ}
    (hd : {p | d p ≠ 0}.Finite) : Module.Finite R (O.mod d) := by
  obtain ⟨a, ha0, ha⟩ := O.exists_clear hd
  let I : FractionalIdeal (nonZeroDivisors R) K :=
    ⟨O.mod d, a, mem_nonZeroDivisors_of_ne_zero ha0, fun b hb => by
      obtain ⟨r, hr⟩ := ha b hb
      exact ⟨r, by rw [Algebra.smul_def]; exact hr.symm⟩⟩
  haveI := FractionalIdeal.isNoetherian I
  exact inferInstanceAs (Module.Finite R (I : Submodule R K))

private theorem exists_ne_zero_mem_mod {d : HtOne R → ℤ} (hd : {p | d p ≠ 0}.Finite) :
    ∃ m ∈ O.mod d, m ≠ 0 := by
  classical
  obtain ⟨a, haS, ha⟩ := O.exists_ord_ge (⊥ : Ideal R) hd.toFinset
    (fun p _ => fun h => p.ne_bot (le_bot_iff.mp h)) (fun p => - d p)
  have ha0 : a ≠ 0 := fun h => haS (h ▸ Submodule.zero_mem _)
  refine ⟨algebraMap R K a, fun _ p => ?_,
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0⟩
  by_cases hp : d p = 0
  · rw [hp]; simpa using O.ord_nonneg p a ha0
  · exact ha p (by simpa using hp)

private theorem isLocalizedModule_mod {d : HtOne R → ℤ} (hne : ∃ m ∈ O.mod d, m ≠ 0) :
    IsLocalizedModule (nonZeroDivisors R) (O.mod d).subtype :=
  isLocalizedModule_subtype _ hne

private theorem isReflexive_mod [IsIntegrallyClosed R] {d : HtOne R → ℤ}
    (hd : {p | d p ≠ 0}.Finite) : Module.IsReflexive R (O.mod d) := by
  haveI := O.finite_mod hd
  haveI := O.isLocalizedModule_mod (O.exists_ne_zero_mem_mod hd)
  rw [MMP.isReflexive_iff_range_eq_iInter_height_eq_one (O.mod d).subtype]
  ext v
  simp only [Submodule.range_subtype, SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro hv p hp _
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hv⟩
  · intro h hv0 p
    obtain ⟨s, hs, hsv⟩ := h p.1 p.2.1 p.2.2
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ p.1.zero_mem)
    have hs' : algebraMap R K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hs0
    have hne : s • v ≠ 0 := by rw [Algebra.smul_def]; exact mul_ne_zero hs' hv0
    have := hsv hne p
    rw [Algebra.smul_def, O.ord_mul p _ _ hs' hv0, O.ord_eq_zero_of_not_mem p hs] at this
    simpa using this

private theorem exists_mem_mod_zpow {d : HtOne R → ℤ} (hd : {p | d p ≠ 0}.Finite) (p : HtOne R)
    {t : K} (ht0 : t ≠ 0) (ht : O.ord p t = 1) :
    ∃ a : R, a ∉ p.1 ∧ algebraMap R K a * t ^ (-d p) ∈ O.mod d := by
  classical
  haveI : p.1.IsPrime := p.2.1
  have hfin : {p' : HtOne R | p' ≠ p ∧ (O.ord p' t ≠ 0 ∨ d p' ≠ 0)}.Finite := by
    refine ((O.finite_ord_ne_zero ht0).union hd).subset fun p' hp' => ?_
    rcases hp'.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨a, haS, ha⟩ := O.exists_ord_ge p.1 hfin.toFinset
    (fun p' hp' => HtOne.not_le_of_ne (hfin.mem_toFinset.mp hp').1)
    (fun p' => -d p' + d p * O.ord p' t)
  have ha0 : a ≠ 0 := fun h => haS (h ▸ p.1.zero_mem)
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  refine ⟨a, haS, fun hne p' => ?_⟩
  rw [O.ord_mul p' _ _ ha' (zpow_ne_zero _ ht0), O.ord_zpow p' ht0]
  have h0 := O.ord_nonneg p' a ha0
  by_cases hpp : p' = p
  · subst hpp
    rw [O.ord_eq_zero_of_not_mem p' haS, ht]
    simp
  · by_cases hF : O.ord p' t ≠ 0 ∨ d p' ≠ 0
    · have := ha p' (by simpa using ⟨hpp, hF⟩)
      nlinarith
    · simp only [not_or, not_not] at hF
      rw [hF.1, hF.2]
      simpa using h0

private theorem rank_mod {d : HtOne R → ℤ} (hne : ∃ m ∈ O.mod d, m ≠ 0) :
    Module.rank R (O.mod d) = 1 := by
  haveI := O.isLocalizedModule_mod hne
  have h := IsLocalizedModule.lift_rank_eq (nonZeroDivisors R) (O.mod d).subtype le_rfl
  rw [← IsFractionRing.rank_right_eq R K K] at h
  simpa using h.symm

end Noeth

end OrdData

universe uA uB uK uL

open TensorProduct in
private theorem descent_aux {A : Type uA} {B : Type uB} {K : Type uK} {L : Type uL} [CommRing A]
    [CommRing B] [IsDomain A] [IsDomain B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
    [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] (M : Submodule A K) [Module.Finite A M] [Module.IsReflexive A M]
    (hrank : Module.rank A M = 1) :
    Function.Injective (LinearMap.liftBaseChange B
      (((Algebra.linearMap K L).restrictScalars A).comp M.subtype)) ∧
    Module.IsReflexive B (LinearMap.range (LinearMap.liftBaseChange B
      (((Algebra.linearMap K L).restrictScalars A).comp M.subtype))) ∧
    (Module.Free B (B ⊗[A] M) → Module.Free A M) := by
  obtain ⟨-, hfree, -, -, hI⟩ :=
    MMP.isReflexive_baseChange_and_free_iff_of_flat_of_rank_eq_one.{uA, uB, uK, uL, uK, uK, uK}
      (A := A) (B := B) K L (M := M) hrank
  obtain ⟨hinj, hPrefl⟩ := hI M
  exact ⟨hinj, hPrefl, hfree.mp⟩

section CoreAux

variable {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsIntegrallyClosed A] [IsIntegrallyClosed B]
  [Algebra A B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]

private theorem ord_algebraMap_eq (OA : OrdData A K) (OB : OrdData B L) (c : HtOne B → HtOne A)
    (hUA : ∀ q (a : A), a ≠ 0 → OB.ord q (algebraMap A L a) = OA.ord (c q) (algebraMap A K a)) :
    ∀ q (k : K), k ≠ 0 → OB.ord q (algebraMap K L k) = OA.ord (c q) k := by
  intro q k hk
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) k
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact hk hab.symm
  have ha' : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha0
  have hb' : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb0
  have haL : algebraMap A L a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha'
  have hbL : algebraMap A L b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb'
  rw [← hab, map_div₀, ← IsScalarTower.algebraMap_apply A K L,
    ← IsScalarTower.algebraMap_apply A K L, div_eq_mul_inv,
    OB.ord_mul q _ _ haL (inv_ne_zero hbL), OB.ord_inv q hbL, hUA q a ha0, hUA q b hb0,
    div_eq_mul_inv, OA.ord_mul _ _ _ ha' (inv_ne_zero hb'), OA.ord_inv _ hb']

private theorem algebraMap_mem_span_inv (OA : OrdData A K) (OB : OrdData B L)
    (c : HtOne B → HtOne A)
    (hU : ∀ q (k : K), k ≠ 0 → OB.ord q (algebraMap K L k) = OA.ord (c q) k)
    {d : HtOne A → ℤ} {ρ : L} (hρ0 : ρ ≠ 0) (hρ : ∀ q, OB.ord q ρ = d (c q)) {m : K}
    (hm : m ∈ OA.mod d) : algebraMap K L m ∈ Submodule.span B {ρ⁻¹} := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm0' : algebraMap K L m ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hm0
  obtain ⟨r, hr⟩ := OB.exists_algebraMap_eq (z := ρ * algebraMap K L m) (fun _ q => by
    rw [OB.ord_mul q _ _ hρ0 hm0', hρ q, hU q _ hm0]
    have := hm hm0 (c q)
    omega)
  refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
  rw [Algebra.smul_def, hr]
  field_simp

private theorem inv_mem_of_isReflexive (OA : OrdData A K) (OB : OrdData B L)
    (c : HtOne B → HtOne A) (hc : ∀ q, (c q).1 = q.1.comap (algebraMap A B))
    (hU : ∀ q (k : K), k ≠ 0 → OB.ord q (algebraMap K L k) = OA.ord (c q) k)
    {d : HtOne A → ℤ} (hd : {p | d p ≠ 0}.Finite) {ρ : L} (hρ0 : ρ ≠ 0)
    (hρ : ∀ q, OB.ord q ρ = d (c q)) (P : Submodule B L) [Module.Finite B P]
    (hPrefl : Module.IsReflexive B P) (hPne : ∃ m ∈ P, m ≠ 0)
    (hP : ∀ m ∈ OA.mod d, algebraMap K L m ∈ P) : ρ⁻¹ ∈ P := by
  haveI := isLocalizedModule_subtype P hPne
  have ρinv : ρ⁻¹ ≠ 0 := inv_ne_zero hρ0
  have key := (MMP.isReflexive_iff_range_eq_iInter_height_eq_one P.subtype).mp hPrefl
  have : ρ⁻¹ ∈ (↑(LinearMap.range P.subtype) : Set L) := by
    rw [key]
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro q hq hqh
    set qq : HtOne B := ⟨q, hq, hqh⟩ with hqq
    obtain ⟨t, ht0, ht1⟩ := OA.exists_unif (c qq)
    obtain ⟨a, ha, hmem⟩ := OA.exists_mem_mod_zpow hd (c qq) ht0 ht1
    have htL0 : algebraMap K L t ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ht0
    have hordt : OB.ord qq (algebraMap K L t) = 1 := by rw [hU qq t ht0, ht1]
    have hu0 : ρ⁻¹ * algebraMap K L t ^ (d (c qq)) ≠ 0 :=
      mul_ne_zero ρinv (zpow_ne_zero _ htL0)
    obtain ⟨e, he, b, hb⟩ := OB.exists_loc qq _ hu0 (by
      rw [OB.ord_mul qq _ _ ρinv (zpow_ne_zero _ htL0), OB.ord_inv qq hρ0, OB.ord_zpow qq htL0,
        hρ qq, hordt]
      simp)
    refine ⟨e * algebraMap A B a, fun h => ?_, ?_⟩
    · rcases hq.mem_or_mem h with h | h
      · exact he h
      · apply ha
        rw [hc qq]
        exact h
    · rw [Submodule.range_subtype]
      have h1 : algebraMap K L t ^ (d (c qq)) * algebraMap K L t ^ (-d (c qq)) = 1 := by
        rw [← zpow_add₀ htL0]
        simp
      have : (e * algebraMap A B a) • ρ⁻¹ =
          b • algebraMap K L (algebraMap A K a * t ^ (-d (c qq))) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_zpow₀,
          ← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A B L, ← hb]
        linear_combination (-(ρ⁻¹ * algebraMap B L e * algebraMap A L a)) * h1
      rw [this]
      exact Submodule.smul_mem _ _ (hP _ hmem)
  simpa using this

private theorem exists_ord_eq_of_free (OA : OrdData A K) {d : HtOne A → ℤ}
    (hd : {p | d p ≠ 0}.Finite) [Module.Free A (OA.mod d)] :
    ∃ s : K, s ≠ 0 ∧ ∀ p, OA.ord p s = d p := by
  haveI : Module.Finite A (OA.mod d) := OA.finite_mod hd
  have hrank : Module.rank A (OA.mod d) = 1 := OA.rank_mod (OA.exists_ne_zero_mem_mod hd)
  have hfr : Module.finrank A (OA.mod d) = 1 := Module.finrank_eq_of_rank_eq hrank
  let bs := Module.finBasisOfFinrankEq A (OA.mod d) hfr
  have hcyc : ∀ m : OA.mod d, ∃ r : A, (m : K) = algebraMap A K r * (bs 0 : K) := by
    intro m
    refine ⟨bs.repr m 0, ?_⟩
    conv_lhs => rw [← bs.sum_repr m]
    simp [Algebra.smul_def]
  have hs0 : ((bs 0 : OA.mod d) : K) ≠ 0 := fun h => bs.ne_zero 0 (Subtype.ext h)
  refine ⟨((bs 0 : OA.mod d) : K)⁻¹, inv_ne_zero hs0, fun p => ?_⟩
  rw [OA.ord_inv p hs0]
  have h1 : -d p ≤ OA.ord p ((bs 0 : OA.mod d) : K) := (bs 0).2 hs0 p
  obtain ⟨t, ht0, ht1⟩ := OA.exists_unif p
  obtain ⟨a, ha, hmem⟩ := OA.exists_mem_mod_zpow hd p ht0 ht1
  obtain ⟨r, hr⟩ := hcyc ⟨_, hmem⟩
  have ha0 : a ≠ 0 := fun h => ha (h ▸ p.1.zero_mem)
  have ha' : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hr
    exact mul_ne_zero ha' (zpow_ne_zero _ ht0) hr
  have hr' : algebraMap A K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hr0
  have h2 := congrArg (OA.ord p) hr
  simp only at h2
  rw [OA.ord_mul p _ _ ha' (zpow_ne_zero _ ht0), OA.ord_zpow p ht0,
    OA.ord_eq_zero_of_not_mem p ha, ht1, OA.ord_mul p _ _ hr' hs0] at h2
  have := OA.ord_nonneg p r hr0
  omega

end CoreAux

open TensorProduct in
/-- **The algebraic core.** Let `A → B` be a flat local homomorphism of Noetherian normal local
domains, with fraction fields `K → L`, such that the contraction `c` of height-one primes of `B`
is a height-one prime of `A` along which orders agree. If `ρ ∈ L` has order `d (c q)` along every
height-one prime `q` of `B`, where `d` has finite support, then some `s ∈ K` has order `d p`
along every height-one prime `p` of `A`. -/
private theorem core {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
    [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] (OA : OrdData A K) (OB : OrdData B L) (c : HtOne B → HtOne A)
    (hc : ∀ q, (c q).1 = q.1.comap (algebraMap A B))
    (hUA : ∀ q (a : A), a ≠ 0 → OB.ord q (algebraMap A L a) = OA.ord (c q) (algebraMap A K a))
    (d : HtOne A → ℤ) (hd : {p | d p ≠ 0}.Finite) (ρ : L) (hρ0 : ρ ≠ 0)
    (hρ : ∀ q, OB.ord q ρ = d (c q)) :
    ∃ s : K, s ≠ 0 ∧ ∀ p, OA.ord p s = d p := by
  classical
  have hU := ord_algebraMap_eq OA OB c hUA
  set M : Submodule A K := OA.mod d with hMdef
  haveI : Module.Finite A M := OA.finite_mod hd
  haveI : Module.IsReflexive A M := OA.isReflexive_mod hd
  have hMne : ∃ m ∈ M, m ≠ 0 := OA.exists_ne_zero_mem_mod hd
  have hrank : Module.rank A M = 1 := OA.rank_mod hMne
  obtain ⟨hinj, hPrefl, hfree⟩ := descent_aux (B := B) (L := L) M hrank
  set j : B ⊗[A] M →ₗ[B] L :=
    LinearMap.liftBaseChange B (((Algebra.linearMap K L).restrictScalars A).comp M.subtype) with hj
  set P : Submodule B L := LinearMap.range j with hP
  have hjtmul : ∀ (b : B) (m : M), j (b ⊗ₜ m) = b • algebraMap K L m := by
    intro b m
    simp [hj]
  have hPm : ∀ m ∈ M, algebraMap K L m ∈ P := fun m hm =>
    ⟨1 ⊗ₜ ⟨m, hm⟩, by rw [hjtmul]; simp⟩
  have ρinv : ρ⁻¹ ≠ 0 := inv_ne_zero hρ0
  have hPle : P ≤ Submodule.span B {ρ⁻¹} := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul b m =>
      rw [hjtmul]
      exact Submodule.smul_mem _ _ (algebraMap_mem_span_inv OA OB c hU hρ0 hρ m.2)
  haveI hPfin : Module.Finite B P := Module.Finite.range j
  have hPne : ∃ m ∈ P, m ≠ 0 := by
    obtain ⟨m, hm, hm0⟩ := hMne
    exact ⟨algebraMap K L m, hPm m hm, (map_ne_zero_iff _ (algebraMap K L).injective).mpr hm0⟩
  have hρmem : ρ⁻¹ ∈ P := inv_mem_of_isReflexive OA OB c hc hU hd hρ0 hρ P hPrefl hPne hPm
  have hPeq : P = Submodule.span B {ρ⁻¹} :=
    le_antisymm hPle ((Submodule.span_singleton_le_iff_mem _ _).mpr hρmem)
  haveI hfreeB : Module.Free B (B ⊗[A] M) := by
    let e1 : (B ⊗[A] M) ≃ₗ[B] P := LinearEquiv.ofInjective j hinj
    let e2 : P ≃ₗ[B] Submodule.span B {ρ⁻¹} := LinearEquiv.ofEq _ _ hPeq
    let e3 := LinearEquiv.toSpanNonzeroSingleton B L ρ⁻¹ ρinv
    exact Module.Free.of_equiv (e1 ≪≫ₗ e2 ≪≫ₗ e3.symm).symm
  haveI : Module.Free A (OA.mod d) := hfree hfreeB
  exact exists_ord_eq_of_free OA hd

end EtaleCartierCore

namespace EtaleCartierInst

open EtaleCartierCore

section DVRFields

variable {R D K : Type*} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D]
  [IsDiscreteValuationRing D] [Field K] [Algebra R D] [Algebra R K] [Algebra D K]
  [IsScalarTower R D K] [IsFractionRing D K]

private theorem ordFrac_ne_zero {x : K} (hx : x ≠ 0) : Ring.ordFrac D x ≠ 0 :=
  (map_ne_zero _).mpr hx

/-- The order of vanishing along a discrete valuation ring, as an integer. -/
private noncomputable def ordD (D : Type*) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    {K : Type*} [Field K] [Algebra D K] [IsFractionRing D K] (x : K) : ℤ :=
  WithZero.log (Ring.ordFrac D x)

private theorem ordD_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordD D (x * y) = ordD D x + ordD D y := by
  unfold ordD
  rw [map_mul, WithZero.log_mul (ordFrac_ne_zero hx) (ordFrac_ne_zero hy)]

private theorem ordD_add {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ordD D x) (ordD D y) ≤ ordD D (x + y) := by
  unfold ordD
  have h := Ring.ordFrac_add (R := D) x y hxy
  rcases min_choice (Ring.ordFrac D x) (Ring.ordFrac D y) with h1 | h1
  · rw [h1] at h
    exact (min_le_left _ _).trans ((WithZero.log_le_log (ordFrac_ne_zero hx)
      (ordFrac_ne_zero hxy)).mpr h)
  · rw [h1] at h
    exact (min_le_right _ _).trans ((WithZero.log_le_log (ordFrac_ne_zero hy)
      (ordFrac_ne_zero hxy)).mpr h)

private theorem ordD_algebraMap_of_isUnit {a : D} (ha : IsUnit a) :
    ordD D (algebraMap D K a) = 0 := by
  unfold ordD
  rw [Ring.ordFrac_of_isUnit ha]
  simp

private theorem ordD_nonneg_of_ne_zero {a : D} (ha : a ≠ 0) : 0 ≤ ordD D (algebraMap D K a) := by
  unfold ordD
  have := Ring.ordFrac_ge_one_of_ne_zero (R := D) (K := K) ha
  have h1 : (1 : ℤᵐ⁰).log = 0 := by simp
  rw [← h1]
  exact (WithZero.log_le_log one_ne_zero (ordFrac_ne_zero ((map_ne_zero_iff _
    (IsFractionRing.injective D K)).mpr ha))).mpr this

private theorem ordD_ne_zero_of_not_isUnit {a : D} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ordD D (algebraMap D K a) ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hu (by simp)
  unfold ordD
  have h1 : Ring.ordFrac D (algebraMap D K (↑u * ϖ ^ n)) = WithZero.exp (n : ℤ) := by
    simp only [map_mul, map_pow]
    rw [Ring.ordFrac_irreducible hϖ, Ring.ordFrac_of_isUnit u.isUnit,
      one_mul, ← WithZero.exp_nsmul]
    simp
  rw [h1, WithZero.log_exp]
  exact_mod_cast hn

private theorem exists_ordD_eq_one : ∃ t : K, t ≠ 0 ∧ ordD D t = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  refine ⟨algebraMap D K ϖ, (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hϖ.ne_zero, ?_⟩
  unfold ordD
  rw [Ring.ordFrac_irreducible hϖ, WithZero.log_exp]

section Loc

variable (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime D p]

include p

private theorem algebraMap_ne_zero {a : R} (ha : a ≠ 0) : algebraMap R D a ≠ 0 := by
  intro h
  exact ha (IsLocalization.injective D (M := p.primeCompl) p.primeCompl_le_nonZeroDivisors
    (h.trans (map_zero _).symm))

private theorem ordD_R_nonneg {a : R} (ha : a ≠ 0) : 0 ≤ ordD D (algebraMap R K a) := by
  rw [IsScalarTower.algebraMap_apply R D K]
  exact ordD_nonneg_of_ne_zero (algebraMap_ne_zero p ha)

private theorem ordD_R_eq_zero_iff {a : R} (ha : a ≠ 0) :
    ordD D (algebraMap R K a) = 0 ↔ a ∉ p := by
  rw [IsScalarTower.algebraMap_apply R D K]
  constructor
  · intro h hap
    refine ordD_ne_zero_of_not_isUnit (algebraMap_ne_zero p ha) ?_ h
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff D p a).mpr hap
  · intro hap
    exact ordD_algebraMap_of_isUnit (IsLocalization.map_units D (⟨a, hap⟩ : p.primeCompl))

private theorem exists_loc_ordD {x : K} (hx : x ≠ 0) (h : 0 ≤ ordD D x) :
    ∃ e ∉ p, ∃ b : R, x * algebraMap R K e = algebraMap R K b := by
  have h1 : 1 ≤ Ring.ordFrac D x := by
    unfold ordD at h
    have := (WithZero.log_le_log one_ne_zero (ordFrac_ne_zero hx)).mp (by simpa using h)
    exact this
  have hne : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal D)) x ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hx
  have h2 : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal D)) x ≤ 1 := by
    rw [Ring.ordFrac_eq_valuation_inv] at h1
    exact (one_le_inv₀ (zero_lt_iff.mpr hne)).mp h1
  obtain ⟨b0, hb0⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h2
  obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective p.primeCompl b0
  refine ⟨s, s.2, a, ?_⟩
  have h3 := IsLocalization.mk'_spec D a s
  change IsLocalization.mk' D a s = b0 at hab
  rw [hab] at h3
  have h4 := congrArg (algebraMap D K) h3
  rw [map_mul, hb0, ← IsScalarTower.algebraMap_apply R D K,
    ← IsScalarTower.algebraMap_apply R D K] at h4
  exact h4

end Loc

end DVRFields

/-- Along a local homomorphism of discrete valuation rings with `𝔪_R R' = 𝔪_{R'}`, the order of
vanishing of an element of `R` is preserved. -/
private theorem ordD_map_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
    [IsFractionRing R' K'] (φ : R →+* R')
    (hφ : (maximalIdeal R).map φ = maximalIdeal R') {r : R} (hr : r ≠ 0) :
    ordD R' (algebraMap R' K' (φ r)) = ordD R (algebraMap R K r) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  unfold ordD
  simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible hϖ',
    Ring.ordFrac_of_isUnit (u.isUnit), Ring.ordFrac_of_isUnit (u.isUnit.map φ)]

section ordFracAlg

private theorem ordFrac_algebraMap_eq {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {K K' : Type*} [Field K] [Field K'] [Algebra R K] [Algebra R K']
    [IsFractionRing R K] [IsFractionRing R K'] (x : R) :
    Ring.ordFrac R (algebraMap R K x) = Ring.ordFrac R (algebraMap R K' x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Ring.ordFrac_eq_ord (K := K) R hx, Ring.ordFrac_eq_ord (K := K') R hx]

private theorem ordFrac_algHom {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {K K' : Type*} [Field K] [Field K'] [Algebra R K] [Algebra R K']
    [IsFractionRing R K] [IsFractionRing R K'] (σ : K →ₐ[R] K') (k : K) :
    Ring.ordFrac R (σ k) = Ring.ordFrac R k := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) k
  dsimp only
  rw [IsFractionRing.mk'_eq_div, map_div₀, AlgHom.commutes, AlgHom.commutes, map_div₀, map_div₀,
    ordFrac_algebraMap_eq (K := K) (K' := K') a,
    ordFrac_algebraMap_eq (K := K) (K' := K') (b : R)]

end ordFracAlg

section Scheme

open CategoryTheory AlgebraicGeometry TopologicalSpace MMP.Mori

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The prime divisor with generic point the point of `X` given by a height-one prime of
`𝒪_{X,y}`. -/
private noncomputable def divOf (y : X) (p : HtOne (X.presheaf.stalk y)) :
    MMP.Mori.PrimeDivisor X :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne
    (X.fromSpecStalk y (⟨p.1, p.2.1⟩ : PrimeSpectrum _))
    ((Stacks.Chow.coheight_fromSpecStalk_eq_height y (⟨p.1, p.2.1⟩ : PrimeSpectrum _)).trans p.2.2)

private theorem divOf_genericPoint (y : X) (p : HtOne (X.presheaf.stalk y)) :
    (divOf y p).genericPoint = X.fromSpecStalk y (⟨p.1, p.2.1⟩ : PrimeSpectrum _) :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

private theorem divOf_specializes (y : X) (p : HtOne (X.presheaf.stalk y)) :
    (divOf y p).genericPoint ⤳ y := by
  rw [divOf_genericPoint]
  exact Stacks.Chow.specializes_fromSpecStalk y _

private theorem mem_support_divOf (y : X) (p : HtOne (X.presheaf.stalk y)) :
    y ∈ (divOf y p).support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact specializes_iff_mem_closure.mp (divOf_specializes y p)

private theorem exists_divOf_eq (y : X) {E : MMP.Mori.PrimeDivisor X} (hE : y ∈ E.support) :
    ∃ p : HtOne (X.presheaf.stalk y), divOf y p = E := by
  have hspec : E.genericPoint ⤳ y := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
    exact specializes_iff_mem_closure.mpr hE
  obtain ⟨q, hq⟩ : E.genericPoint ∈ Set.range (X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact hspec
  have h1 : q.asIdeal.height = 1 := by
    rw [← Stacks.Chow.coheight_fromSpecStalk_eq_height y q, hq]
    exact E.coheight_genericPoint
  refine ⟨⟨q.asIdeal, q.isPrime, h1⟩, ?_⟩
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective ((divOf_genericPoint y _).trans hq)

/-- The stalk at the generic point of a component is a field. -/
private noncomputable instance fieldOfComp (Z : irreducibleComponents X) :
    Field (X.presheaf.stalk (componentGenericPoint X Z)) :=
  (RationalFunctions.isField_stalk X Z).toField

private theorem valuation_eq_ordFrac (E : MMP.Mori.PrimeDivisor X)
    (x : X.presheaf.stalk (componentGenericPoint X E.component)) :
    letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
      E.toComponent.hom.toAlgebra
    haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
    haveI : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
    E.valuation x = Ring.ordFrac E.localRing x := by
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  exact ordFrac_algHom (IsLocalization.algEquiv (nonZeroDivisors E.localRing)
    (X.presheaf.stalk (componentGenericPoint X E.component)) (FractionRing E.localRing)).toAlgHom x

/-- `ord_E` on the function field of the component `Z = E.component`. -/
private noncomputable def ordAt (E : MMP.Mori.PrimeDivisor X) {Z : irreducibleComponents X}
    (h : Z = E.component) (φ : X.presheaf.stalk (componentGenericPoint X Z)) : ℤ := by
  subst h
  exact WithZero.log (E.valuation φ)

private theorem ordAt_rfl (E : MMP.Mori.PrimeDivisor X)
    (x : X.presheaf.stalk (componentGenericPoint X E.component)) :
    ordAt E rfl x = WithZero.log (E.valuation x) := rfl

private theorem ordAt_eq_ordD (E : MMP.Mori.PrimeDivisor X)
    (x : X.presheaf.stalk (componentGenericPoint X E.component)) :
    letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
      E.toComponent.hom.toAlgebra
    haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
    haveI := E.isDiscreteValuationRing_localRing
    ordAt E rfl x = ordD E.localRing x := by
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := E.isDiscreteValuationRing_localRing
  haveI : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  rw [ordAt_rfl]
  unfold ordD
  rw [valuation_eq_ordFrac]

private theorem ordAt_mul (E : MMP.Mori.PrimeDivisor X) {Z : irreducibleComponents X}
    (h : Z = E.component) {x x' : X.presheaf.stalk (componentGenericPoint X Z)} (hx : x ≠ 0)
    (hx' : x' ≠ 0) : ordAt E h (x * x') = ordAt E h x + ordAt E h x' := by
  subst h
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := E.isDiscreteValuationRing_localRing
  simp only [ordAt_eq_ordD]
  exact ordD_mul hx hx'

private theorem ordAt_add (E : MMP.Mori.PrimeDivisor X) {Z : irreducibleComponents X}
    (h : Z = E.component) {x x' : X.presheaf.stalk (componentGenericPoint X Z)} (hx : x ≠ 0)
    (hx' : x' ≠ 0) (hxx' : x + x' ≠ 0) :
    min (ordAt E h x) (ordAt E h x') ≤ ordAt E h (x + x') := by
  subst h
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := E.isDiscreteValuationRing_localRing
  simp only [ordAt_eq_ordD]
  exact ordD_add hx hx' hxx'

private theorem exists_ordAt_eq_one (E : MMP.Mori.PrimeDivisor X) {Z : irreducibleComponents X}
    (h : Z = E.component) :
    ∃ t : X.presheaf.stalk (componentGenericPoint X Z), t ≠ 0 ∧ ordAt E h t = 1 := by
  subst h
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := E.isDiscreteValuationRing_localRing
  simp only [ordAt_eq_ordD]
  obtain ⟨t, ht, ht1⟩ := exists_ordD_eq_one (D := E.localRing) (K := X.presheaf.stalk
    (componentGenericPoint X E.component))
  exact ⟨t, ht, ht1⟩

private theorem ordAt_fields (y : X) {Z : irreducibleComponents X} (hy : y ∈ Z.1)
    (E : MMP.Mori.PrimeDivisor X) (h : Z = E.component)
    (p : PrimeSpectrum (X.presheaf.stalk y)) (hE : X.fromSpecStalk y p = E.genericPoint) :
    letI : Algebra (X.presheaf.stalk y) (X.presheaf.stalk (componentGenericPoint X Z)) :=
      (stalkToRationalFunctions X hy).hom.toAlgebra
    (∀ a : X.presheaf.stalk y, a ≠ 0 →
      0 ≤ ordAt E h (algebraMap (X.presheaf.stalk y) _ a)) ∧
    (∀ a : X.presheaf.stalk y, a ≠ 0 →
      (ordAt E h (algebraMap (X.presheaf.stalk y) _ a) = 0 ↔ a ∉ p.asIdeal)) ∧
    (∀ φ : X.presheaf.stalk (componentGenericPoint X Z), φ ≠ 0 → 0 ≤ ordAt E h φ →
      ∃ e ∉ p.asIdeal, ∃ b : X.presheaf.stalk y,
        φ * algebraMap (X.presheaf.stalk y) _ e = algebraMap (X.presheaf.stalk y) _ b) := by
  subst h
  have hspec : E.genericPoint ⤳ y := hE ▸ Stacks.Chow.specializes_fromSpecStalk y p
  letI : Algebra (X.presheaf.stalk y) (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    (stalkToRationalFunctions X hy).hom.toAlgebra
  letI : Algebra (X.presheaf.stalk y) E.localRing :=
    (X.presheaf.stalkSpecializes hspec).hom.toAlgebra
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := E.isDiscreteValuationRing_localRing
  haveI hloc := Stacks.Chow.isLocalization_stalk_of_specializes hspec p hE
  haveI : IsScalarTower (X.presheaf.stalk y) E.localRing
      (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    IsScalarTower.of_algebraMap_eq fun r => (E.toComponent_stalkSpecializes hspec hy r).symm
  haveI : IsFractionRing (X.presheaf.stalk y)
      (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    isFractionRing_stalkToRationalFunctions hy
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun φ hφ hnn => ?_⟩
  · rw [ordAt_eq_ordD]
    exact ordD_R_nonneg p.asIdeal ha
  · rw [ordAt_eq_ordD]
    exact ordD_R_eq_zero_iff p.asIdeal ha
  · rw [ordAt_eq_ordD] at hnn
    exact exists_loc_ordD p.asIdeal hφ hnn

private theorem eq_comp_divOf (y : X) {Z : irreducibleComponents X} (hy : y ∈ Z.1)
    (p : HtOne (X.presheaf.stalk y)) : Z = (divOf y p).component :=
  eq_of_mem_irreducibleComponents hy ((divOf y p).support_subset_component (mem_support_divOf y p))

/-- The orders along the prime divisors through `y` on the function field of the component. -/
private noncomputable def ordDataOfScheme (y : X) {Z : irreducibleComponents X} (hy : y ∈ Z.1) :
    @OrdData (X.presheaf.stalk y) (X.presheaf.stalk (componentGenericPoint X Z)) _ _
      (stalkToRationalFunctions X hy).hom.toAlgebra :=
  @OrdData.mk (X.presheaf.stalk y) (X.presheaf.stalk (componentGenericPoint X Z)) _ _
    (stalkToRationalFunctions X hy).hom.toAlgebra
    (fun p φ => ordAt (divOf y p) (eq_comp_divOf y hy p) φ)
    (fun p x x' hx hx' => ordAt_mul _ _ hx hx')
    (fun p x x' hx hx' h => ordAt_add _ _ hx hx' h)
    (fun p a ha =>
      (ordAt_fields y hy _ (eq_comp_divOf y hy p) ⟨p.1, p.2.1⟩
        (divOf_genericPoint y p).symm).1 a ha)
    (fun p a ha =>
      (ordAt_fields y hy _ (eq_comp_divOf y hy p) ⟨p.1, p.2.1⟩
        (divOf_genericPoint y p).symm).2.1 a ha)
    (fun p => exists_ordAt_eq_one _ _)
    (fun p φ hφ h =>
      (ordAt_fields y hy _ (eq_comp_divOf y hy p) ⟨p.1, p.2.1⟩
        (divOf_genericPoint y p).symm).2.2 φ hφ h)

/-- Only finitely many points of codimension one of the closure of `η` inside an affine open `V`
lie outside an open `U` containing `η`. -/
private theorem finite_local {V : X.Opens} (hV : IsAffineOpen V) (η : X) (U : X.Opens)
    (hη : η ∈ U) :
    {z : X | z ∈ V ∧ z ∈ closure {η} ∧ z ∉ U ∧ Order.coheight z = 1}.Finite := by
  by_cases hηV : η ∈ V
  swap
  · convert Set.finite_empty
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hzV, hzcl, -, -⟩
    exact hηV ((specializes_iff_mem_closure.mpr hzcl).mem_open V.isOpen hzV)
  haveI : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  haveI : AlgebraicGeometry.IsNoetherian V.toScheme := ⟨⟩
  let η' : V.toScheme := ⟨η, hηV⟩
  have hfin := finite_coheight_eq_one_mem_closure_notMem (X := V.toScheme) η' (V.ι ⁻¹ᵁ U) hη
  refine (hfin.image V.ι).subset ?_
  rintro z ⟨hzV, hzcl, hzU, hzco⟩
  let z' : V.toScheme := ⟨z, hzV⟩
  refine ⟨z', ⟨?_, hzU, ?_⟩, rfl⟩
  · rw [V.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    exact hzcl
  · rw [← hzco]
    exact (Topology.IsOpenEmbedding.coheight_eq (x := z') V.ι V.ι.isOpenEmbedding).symm

open scoped Classical in
/-- The unit of `K(X)` which is `u` on the factor `Z` and `1` on the other factors. -/
private noncomputable def extUnit (Z : irreducibleComponents X)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) : (RationalFunctions X)ˣ :=
  (RationalFunctions.unitsEquiv X).symm (Function.update 1 Z u)

open scoped Classical in
private theorem extUnit_apply_self (Z : irreducibleComponents X)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) :
    ((extUnit Z u : RationalFunctions X) Z) =
      (u : X.presheaf.stalk (componentGenericPoint X Z)) := by
  simp [extUnit, RationalFunctions.unitsEquiv]

open scoped Classical in
private theorem extUnit_apply_ne {Z Z' : irreducibleComponents X}
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) (h : Z' ≠ Z) :
    ((extUnit Z u : RationalFunctions X) Z') = 1 := by
  simp [extUnit, RationalFunctions.unitsEquiv, Function.update_of_ne h]

private theorem ord_extUnit_ne (Z : irreducibleComponents X)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) (E : MMP.Mori.PrimeDivisor X)
    (h : E.component ≠ Z) : E.ord (extUnit Z u) = 0 := by
  have := E.valuation_component (extUnit Z u)
  rw [extUnit_apply_ne u h, map_one] at this
  have h2 : WithZero.exp (E.ord (extUnit Z u)) = WithZero.exp 0 := by rw [← this]; simp
  exact WithZero.exp_injective h2

private theorem ord_extUnit_self (Z : irreducibleComponents X)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) (E : MMP.Mori.PrimeDivisor X)
    (h : Z = E.component) :
    E.ord (extUnit Z u) = ordAt E h (u : X.presheaf.stalk (componentGenericPoint X Z)) := by
  subst h
  have := E.valuation_component (extUnit E.component u)
  have h1 : (extUnit E.component u : RationalFunctions X) E.component =
      (u : X.presheaf.stalk (componentGenericPoint X E.component)) :=
    extUnit_apply_self E.component u
  rw [h1] at this
  rw [ordAt_rfl, this, WithZero.log_exp]

private theorem valuation_germ_eq_one (E : MMP.Mori.PrimeDivisor X) {W : X.Opens}
    (hE : E.genericPoint ∈ W) (a : Γ(X, W)) (ha : E.genericPoint ∈ X.basicOpen a)
    (hη : componentGenericPoint X E.component ∈ W) :
    E.valuation (X.presheaf.germ W (componentGenericPoint X E.component) hη a) = 1 := by
  have hu : IsUnit (X.presheaf.germ W E.genericPoint hE a) :=
    (Scheme.mem_basicOpen X a _ hE).mp ha
  have h1 := E.valuation_toComponent_of_isUnit hu
  have h2 : E.toComponent.hom (X.presheaf.germ W E.genericPoint hE a) =
      X.presheaf.germ W (componentGenericPoint X E.component) hη a :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  rwa [h2] at h1

private theorem ordAt_ratio_eq_zero (E : MMP.Mori.PrimeDivisor X) {W : X.Opens}
    (hE : E.genericPoint ∈ W) (hη : componentGenericPoint X E.component ∈ W)
    (a b : Γ(X, W)) (ha : E.genericPoint ∈ X.basicOpen a) (hb : E.genericPoint ∈ X.basicOpen b)
    (u : (X.presheaf.stalk (componentGenericPoint X E.component))ˣ)
    (hu : (u : X.presheaf.stalk (componentGenericPoint X E.component)) =
      X.presheaf.germ W _ hη a / X.presheaf.germ W _ hη b) : ordAt E rfl (u : _) = 0 := by
  rw [ordAt_rfl, hu, map_div₀, valuation_germ_eq_one E hE a ha hη,
    valuation_germ_eq_one E hE b hb hη]
  simp

/-- Near a point `x`, a unit of `K(X)` which is trivial off one component has nonzero order along
only finitely many prime divisors meeting a neighbourhood of `x`. -/
private theorem finite_ord_near (x : X) {Z : irreducibleComponents X} (hx : x ∈ Z.1)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ) :
    ∃ V : X.Opens, x ∈ V ∧
      {E : MMP.Mori.PrimeDivisor X | (E.support ∩ V).Nonempty ∧
        E.ord (extUnit Z u) ≠ 0}.Finite := by
  letI : Algebra (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) :=
    (stalkToRationalFunctions X hx).hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions hx
  obtain ⟨a₀, b₀, hb₀, hab⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x)
    (u : X.presheaf.stalk (componentGenericPoint X Z))
  obtain ⟨V₁, m₁, s₁, h₁⟩ := X.presheaf.germ_exist a₀
  obtain ⟨V₂, m₂, s₂, h₂⟩ := X.presheaf.germ_exist b₀
  obtain ⟨W, hW, hxW, hWsub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := V₁ ⊓ V₂) ⟨m₁, m₂⟩
  have hW1 : W ≤ V₁ := fun w hw => (hWsub hw).1
  have hW2 : W ≤ V₂ := fun w hw => (hWsub hw).2
  set a : Γ(X, W) := X.presheaf.map (homOfLE hW1).op s₁ with ha_def
  set b : Γ(X, W) := X.presheaf.map (homOfLE hW2).op s₂ with hb_def
  have hspec : componentGenericPoint X Z ⤳ x :=
    (isGenericPoint_componentGenericPoint X Z).specializes hx
  have hηW : componentGenericPoint X Z ∈ W := hspec.mem_open W.isOpen hxW
  have hga : X.presheaf.germ W x hxW a = a₀ := by
    rw [ha_def, TopCat.Presheaf.germ_res_apply]; exact h₁
  have hgb : X.presheaf.germ W x hxW b = b₀ := by
    rw [hb_def, TopCat.Presheaf.germ_res_apply]; exact h₂
  have hηa : X.presheaf.germ W _ hηW a = algebraMap (X.presheaf.stalk x) _ a₀ := by
    rw [← hga]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).symm
  have hηb : X.presheaf.germ W _ hηW b = algebraMap (X.presheaf.stalk x) _ b₀ := by
    rw [← hgb]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).symm
  have hb0 : algebraMap (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) b₀
      ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₀
  have ha0 : algebraMap (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) a₀
      ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab
    exact u.ne_zero hab.symm
  have hηA : componentGenericPoint X Z ∈ X.basicOpen a :=
    (Scheme.mem_basicOpen X a _ hηW).mpr (by rw [hηa]; exact IsUnit.mk0 _ ha0)
  have hηB : componentGenericPoint X Z ∈ X.basicOpen b :=
    (Scheme.mem_basicOpen X b _ hηW).mpr (by rw [hηb]; exact IsUnit.mk0 _ hb0)
  have hfa := finite_local hW (componentGenericPoint X Z) (X.basicOpen a) hηA
  have hfb := finite_local hW (componentGenericPoint X Z) (X.basicOpen b) hηB
  refine ⟨W, hxW, ?_⟩
  refine Set.Finite.of_finite_image ((hfa.union hfb).subset ?_)
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective.injOn
  rintro - ⟨E, ⟨hEW, hE0⟩, rfl⟩
  have hcomp : E.component = Z := by
    by_contra hne
    exact hE0 (ord_extUnit_ne Z u E hne)
  have hgW : E.genericPoint ∈ W := (E.genericPoint_mem_iff W).mpr hEW
  have hcl : E.genericPoint ∈ closure {componentGenericPoint X Z} := by
    rw [(isGenericPoint_componentGenericPoint X Z).def, ← hcomp]
    exact E.genericPoint_mem_component
  by_cases hA : E.genericPoint ∈ X.basicOpen a
  · by_cases hB : E.genericPoint ∈ X.basicOpen b
    · exfalso
      apply hE0
      rw [ord_extUnit_self Z u E hcomp.symm]
      subst hcomp
      refine ordAt_ratio_eq_zero E hgW hηW a b hA hB u ?_
      rw [hηa, hηb, ← hab]
    · exact Or.inr ⟨hgW, hcl, hB, E.coheight_genericPoint⟩
  · exact Or.inl ⟨hgW, hcl, hA, E.coheight_genericPoint⟩

private theorem ord_eq_ordAt (E : MMP.Mori.PrimeDivisor X) {Z : irreducibleComponents X}
    (h : Z = E.component) (φ : (RationalFunctions X)ˣ) :
    E.ord φ = ordAt E h ((φ : RationalFunctions X) Z) := by
  subst h
  rw [ordAt_rfl, E.valuation_component φ, WithZero.log_exp]

private theorem divOf_injective (y : X) : Function.Injective (divOf y) := by
  intro p p' h
  have h1 : X.fromSpecStalk y (⟨p.1, p.2.1⟩ : PrimeSpectrum _) =
      X.fromSpecStalk y (⟨p'.1, p'.2.1⟩ : PrimeSpectrum _) := by
    rw [← divOf_genericPoint, ← divOf_genericPoint, h]
  exact Subtype.ext (congrArg PrimeSpectrum.asIdeal (Scheme.Hom.injective (X.fromSpecStalk y) h1))

/-- If a unit of `K(X)` has order `D_E` along every prime divisor through `x`, it is a local
equation of `D` on a neighbourhood of `x`. -/
private theorem exists_isLocalEquation_extUnit {D : MMP.Mori.Divisor X} (x : X)
    {Z : irreducibleComponents X} (hx : x ∈ Z.1)
    (u : (X.presheaf.stalk (componentGenericPoint X Z))ˣ)
    (h : ∀ E : MMP.Mori.PrimeDivisor X, x ∈ E.support → D.coeff E = E.ord (extUnit Z u)) :
    ∃ V : X.Opens, x ∈ V ∧ D.IsLocalEquation V (extUnit Z u) := by
  obtain ⟨W, hxW, hfinW⟩ := finite_ord_near x hx u
  set Bad := {E : MMP.Mori.PrimeDivisor X | (E.support ∩ (W : Set X)).Nonempty ∧
    D.coeff E ≠ E.ord (extUnit Z u)}
  have hfin : Bad.Finite := by
    refine ((D.support.finite_toSet).union hfinW).subset ?_
    rintro E ⟨hEW, hE⟩
    by_cases h0 : E.ord (extUnit Z u) = 0
    · exact Or.inl (Finsupp.mem_support_iff.mpr (h0 ▸ hE))
    · exact Or.inr ⟨hEW, h0⟩
  have hZ : IsClosed (⋃ E ∈ Bad, E.support) :=
    hfin.isClosed_biUnion fun E _ => E.idealSheaf.support.isClosed
  refine ⟨W ⊓ ⟨_, hZ.isOpen_compl⟩, ⟨hxW, fun hxZ => ?_⟩, fun E hE => ?_⟩
  · obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hxZ
    exact hE.2 (h E hxE)
  · by_contra hne
    obtain ⟨y, hyE, hyW, hyZ⟩ := hE
    exact hyZ (Set.mem_biUnion ⟨⟨y, hyE, hyW⟩, hne⟩ hyE)

end Scheme

section Etale

open CategoryTheory AlgebraicGeometry TopologicalSpace MMP.Mori

variable {W X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian W]
  [IsNormal W] (g : W ⟶ X) [Etale g]

private theorem map_fromSpecStalk (z : W) (q : PrimeSpectrum (W.presheaf.stalk z)) :
    g (W.fromSpecStalk z q) =
      X.fromSpecStalk (g z) (PrimeSpectrum.comap (g.stalkMap z).hom q) := by
  have h := congrArg (fun f => f q) (Scheme.SpecMap_stalkMap_fromSpecStalk g (x := z))
  exact h.symm

private theorem comap_height_eq_one (z : W) (q : HtOne (W.presheaf.stalk z)) :
    (q.1.comap (g.stalkMap z).hom).height = 1 := by
  obtain ⟨Γ, hΓ⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq g (divOf z q)
  have h1 : g (divOf z q).genericPoint =
      X.fromSpecStalk (g z) (PrimeSpectrum.comap (g.stalkMap z).hom ⟨q.1, q.2.1⟩) := by
    rw [divOf_genericPoint]; exact map_fromSpecStalk g z _
  have h2 := Stacks.Chow.coheight_fromSpecStalk_eq_height (g z)
    (PrimeSpectrum.comap (g.stalkMap z).hom ⟨q.1, q.2.1⟩)
  rw [← h1, ← hΓ, Γ.coheight_genericPoint] at h2
  exact h2.symm

/-- The contraction of a height-one prime of `𝒪_{W,z}` to `𝒪_{X,g z}`. -/
private noncomputable def comapPrime (z : W) (q : HtOne (W.presheaf.stalk z)) :
    HtOne (X.presheaf.stalk (g z)) :=
  ⟨q.1.comap (g.stalkMap z).hom, haveI := q.2.1; Ideal.comap_isPrime _ _,
    comap_height_eq_one g z q⟩

private theorem map_divOf_genericPoint (z : W) (q : HtOne (W.presheaf.stalk z)) :
    g (divOf z q).genericPoint = (divOf (g z) (comapPrime g z q)).genericPoint := by
  rw [divOf_genericPoint, divOf_genericPoint]
  exact map_fromSpecStalk g z _

/-- Étale morphisms preserve orders of vanishing at height-one primes: the unramifiedness
`𝔪_{g η'} 𝒪_{W,η'} = 𝔪_{η'}` identifies the orders of an element of `𝒪_{X,g z}` along `Γ` and
along `Γ'`. -/
private theorem ordAt_stalkMap (z : W) {Z' : irreducibleComponents W} (hz : z ∈ Z'.1)
    {Z : irreducibleComponents X} (hx : g z ∈ Z.1) (E' : MMP.Mori.PrimeDivisor W)
    (E : MMP.Mori.PrimeDivisor X)
    (h' : Z' = E'.component) (h : Z = E.component)
    (hE : g E'.genericPoint = E.genericPoint) (hspec' : E'.genericPoint ⤳ z)
    (a : X.presheaf.stalk (g z)) (ha : a ≠ 0) :
    ordAt E' h' ((stalkToRationalFunctions W hz).hom ((g.stalkMap z).hom a)) =
      ordAt E h ((stalkToRationalFunctions X hx).hom a) := by
  subst h' h
  have hspecE : E.genericPoint ⤳ g z := hE ▸ g.base.hom.map_specializes hspec'
  have hsp : g E'.genericPoint ⤳ E.genericPoint := hE ▸ specializes_rfl
  haveI := E.isDiscreteValuationRing_localRing
  haveI := E'.isDiscreteValuationRing_localRing
  letI : Algebra E.localRing (X.presheaf.stalk (componentGenericPoint X E.component)) :=
    E.toComponent.hom.toAlgebra
  letI : Algebra E'.localRing (W.presheaf.stalk (componentGenericPoint W E'.component)) :=
    E'.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI := isFractionRing_stalkToRationalFunctions E'.genericPoint_mem_component
  have e1 : (stalkToRationalFunctions W hz).hom ((g.stalkMap z).hom a) =
      E'.toComponent.hom (W.presheaf.stalkSpecializes hspec' ((g.stalkMap z).hom a)) :=
    (E'.toComponent_stalkSpecializes hspec' hz _).symm
  have e2 : (stalkToRationalFunctions X hx).hom a =
      E.toComponent.hom (X.presheaf.stalkSpecializes hspecE a) :=
    (E.toComponent_stalkSpecializes hspecE hx a).symm
  have hiso : IsIso (X.presheaf.stalkSpecializes hsp) := by
    rw [show X.presheaf.stalkSpecializes hsp =
      (X.presheaf.stalkCongr (Inseparable.of_eq hE)).inv from rfl]
    infer_instance
  have hsurj : Function.Surjective (X.presheaf.stalkSpecializes hsp).hom :=
    (ConcreteCategory.bijective_of_isIso (X.presheaf.stalkSpecializes hsp)).2
  have e3 : W.presheaf.stalkSpecializes hspec' ((g.stalkMap z).hom a) =
      (g.stalkMap E'.genericPoint).hom ((X.presheaf.stalkSpecializes hsp).hom
        ((X.presheaf.stalkSpecializes hspecE).hom a)) := by
    rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply g E'.genericPoint z hspec' a]
    congr 1
    have : (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.stalkSpecializes hspecE).hom a) =
        (X.presheaf.stalkSpecializes hspecE ≫ X.presheaf.stalkSpecializes hsp).hom a := rfl
    rw [this, TopCat.Presheaf.stalkSpecializes_comp]
  have hr0 : X.presheaf.stalkSpecializes hspecE a ≠ 0 := by
    intro h0
    have := e2
    rw [h0, map_zero] at this
    exact ha (stalkToRationalFunctions_injective hx (this.trans (map_zero _).symm))
  let φ : E.localRing →+* E'.localRing :=
    (g.stalkMap E'.genericPoint).hom.comp (X.presheaf.stalkSpecializes hsp).hom
  have hφ : (IsLocalRing.maximalIdeal E.localRing).map φ =
      IsLocalRing.maximalIdeal E'.localRing := by
    rw [← Ideal.map_map, IsLocalRing.map_maximalIdeal_of_surjective _ hsurj]
    exact (MMP.Etale.stalkMap_structure g E'.genericPoint).2.2.1
  rw [ordAt_eq_ordD, ordAt_eq_ordD, e1, e2, e3]
  exact ordD_map_eq (K := X.presheaf.stalk (componentGenericPoint X E.component))
    (K' := W.presheaf.stalk (componentGenericPoint W E'.component)) φ hφ hr0

/-- If the orders of a unit `ρ` of `K(W)` along the prime divisors of `W` meeting `W₀` agree with
the coefficients of `D`, then `D` has a local equation on an open neighbourhood of `g z`. -/
private theorem main (z : W) (D : MMP.Mori.Divisor X) (W₀ : W.Opens) (hz : z ∈ W₀)
    (ρ : (RationalFunctions W)ˣ)
    (hρ : ∀ (Γ' : MMP.Mori.PrimeDivisor W) (Γ : MMP.Mori.PrimeDivisor X),
      (Γ'.support ∩ W₀).Nonempty → g Γ'.genericPoint = Γ.genericPoint →
      Γ'.ord ρ = D.coeff Γ) :
    ∃ U : X.Opens, g z ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation U φ := by
  have hxZ : g z ∈ (pointComponent (g z)).1 := mem_pointComponent (g z)
  have hzZ : z ∈ (pointComponent z).1 := mem_pointComponent z
  letI algAK : Algebra (X.presheaf.stalk (g z))
      (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z)))) :=
    (stalkToRationalFunctions X hxZ).hom.toAlgebra
  haveI : IsFractionRing (X.presheaf.stalk (g z))
      (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z)))) :=
    isFractionRing_stalkToRationalFunctions hxZ
  letI algBL : Algebra (W.presheaf.stalk z)
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    (stalkToRationalFunctions W hzZ).hom.toAlgebra
  haveI : IsFractionRing (W.presheaf.stalk z)
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    isFractionRing_stalkToRationalFunctions hzZ
  letI algAB : Algebra (X.presheaf.stalk (g z)) (W.presheaf.stalk z) :=
    (g.stalkMap z).hom.toAlgebra
  obtain ⟨hflat, hlocal, -⟩ := MMP.Etale.stalkMap_structure g z
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (g z)) (W.presheaf.stalk z)) := hlocal
  haveI : Module.Flat (X.presheaf.stalk (g z)) (W.presheaf.stalk z) := by
    rwa [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
  haveI : IsIntegrallyClosed (X.presheaf.stalk (g z)) := IsNormal.stalk_normal (g z)
  haveI : IsIntegrallyClosed (W.presheaf.stalk z) := IsNormal.stalk_normal z
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk (g z)) (W.presheaf.stalk z)) :=
    (MMP.faithfullyFlat_and_injective_of_flat_of_isLocalHom).2.2
  letI algAL : Algebra (X.presheaf.stalk (g z))
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    ((algebraMap (W.presheaf.stalk z)
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z)))).comp
      (algebraMap (X.presheaf.stalk (g z)) (W.presheaf.stalk z))).toAlgebra
  haveI : IsScalarTower (X.presheaf.stalk (g z)) (W.presheaf.stalk z)
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hinjAL : Function.Injective (algebraMap (X.presheaf.stalk (g z))
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z)))) :=
    (IsFractionRing.injective (W.presheaf.stalk z)
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z)))).comp hinj
  letI algKL : Algebra (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z))))
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    (IsFractionRing.lift (A := X.presheaf.stalk (g z)) (K := X.presheaf.stalk
      (componentGenericPoint X (pointComponent (g z)))) hinjAL).toAlgebra
  haveI : IsScalarTower (X.presheaf.stalk (g z))
      (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z))))
      (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (IsFractionRing.lift_algebraMap (K := X.presheaf.stalk
        (componentGenericPoint X (pointComponent (g z)))) hinjAL a).symm)
  set OA := ordDataOfScheme (g z) hxZ with hOA
  set OB := ordDataOfScheme z hzZ with hOB
  let c : HtOne (W.presheaf.stalk z) → HtOne (X.presheaf.stalk (g z)) := comapPrime g z
  have hc : ∀ q, (c q).1 =
      q.1.comap (algebraMap (X.presheaf.stalk (g z)) (W.presheaf.stalk z)) :=
    fun q => rfl
  have hUA : ∀ q (a : X.presheaf.stalk (g z)), a ≠ 0 →
      OB.ord q (algebraMap (X.presheaf.stalk (g z))
        (W.presheaf.stalk (componentGenericPoint W (pointComponent z))) a) =
      OA.ord (c q) (algebraMap (X.presheaf.stalk (g z))
        (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z)))) a) := by
    intro q a ha
    exact ordAt_stalkMap g z hzZ hxZ (divOf z q) (divOf (g z) (c q))
      (eq_comp_divOf z hzZ q) (eq_comp_divOf (g z) hxZ (c q)) (map_divOf_genericPoint g z q)
      (divOf_specializes z q) a ha
  let d : HtOne (X.presheaf.stalk (g z)) → ℤ := fun p => D.coeff (divOf (g z) p)
  have hd : {p | d p ≠ 0}.Finite := by
    refine (D.support.finite_toSet.preimage (f := divOf (g z))
      (divOf_injective _).injOn).subset ?_
    exact fun p hp => Finsupp.mem_support_iff.mpr hp
  have hρ0 : ((ρ : RationalFunctions W) (pointComponent z)) ≠ 0 :=
    (ρ.isUnit.map (Pi.evalMonoidHom _ (pointComponent z))).ne_zero
  have hρq : ∀ q, OB.ord q ((ρ : RationalFunctions W) (pointComponent z)) = d (c q) := by
    intro q
    exact (ord_eq_ordAt (divOf z q) (eq_comp_divOf z hzZ q) ρ).symm.trans
      (hρ (divOf z q) (divOf (g z) (c q)) ⟨z, mem_support_divOf z q, hz⟩
        (map_divOf_genericPoint g z q))
  obtain ⟨s, hs0, hs⟩ := core OA OB c hc hUA d hd _ hρ0 hρq
  let u : (X.presheaf.stalk (componentGenericPoint X (pointComponent (g z))))ˣ :=
    Units.mk0 s hs0
  have h : ∀ E : MMP.Mori.PrimeDivisor X, g z ∈ E.support →
      D.coeff E = E.ord (extUnit (pointComponent (g z)) u) := by
    intro E hE
    obtain ⟨p, rfl⟩ := exists_divOf_eq (g z) hE
    rw [ord_extUnit_self _ u _ (eq_comp_divOf (g z) hxZ p)]
    exact (hs p).symm
  obtain ⟨V, hxV, hV⟩ := exists_isLocalEquation_extUnit (g z) hxZ u h
  exact ⟨V, hxV, _, hV⟩

end Etale

end EtaleCartierInst

end EtaleCartierHelpers

/-- **Étale descent of the Cartier property.** Let `g : W ⟶ X` be an étale morphism of locally
Noetherian normal schemes, `z ∈ W`, `D` a divisor on `X`, `W₀` an open neighbourhood of `z` and
`ρ` a unit of `K(W)` with `v_{Γ'}(ρ) = coeff_Γ D` whenever `Γ'` is a prime divisor of `W` meeting
`W₀` and `Γ` is the prime divisor of `X` with `g η_{Γ'} = η_Γ`. Then `D` has a local equation on
an open neighbourhood of `g z`. -/
@[mmp "lem_tsr_tor_etale_cartier_descent"]
public theorem exists_isLocalEquation_of_etale {W X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ X) [Etale g] (z : W)
    (D : Divisor X) (W₀ : W.Opens) (hz : z ∈ W₀) (ρ : (RationalFunctions W)ˣ)
    (hρ : ∀ (Γ' : PrimeDivisor W) (Γ : PrimeDivisor X), (Γ'.support ∩ W₀).Nonempty →
      g Γ'.genericPoint = Γ.genericPoint → Γ'.ord ρ = D.coeff Γ) :
    ∃ U : X.Opens, g z ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation U φ :=
  EtaleCartierInst.main g z D W₀ hz ρ hρ

end MMP.Mori.Divisor
