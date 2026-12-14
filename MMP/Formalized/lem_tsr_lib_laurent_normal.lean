module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Group algebras of lattices are Laurent polynomial rings

Let `M` be a free abelian group of finite rank with basis `b : ι → M`, and let `k` be a field.
The group algebra `k[M] = AddMonoidAlgebra k M` has `k`-basis the characters `χ^m`, with
`χ^m χ^{m'} = χ^{m + m'}`. The `k`-algebra map `k[X_i : i ∈ ι] → k[M]`, `X_i ↦ χ^{b i}`, makes
`k[M]` the localization of the polynomial ring at the powers of `∏ i, X_i`; that is, `k[M]` is the
Laurent polynomial ring in the variables `χ^{b i}`. Consequently `k[M]` is a Noetherian integrally
closed domain.

## Main results

* `isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra`: the localization statement
  together with Noetherianity, integrality and integral closedness of `k[M]`.

## Implementation notes

The result is stated over an arbitrary field `k`. A basis of `M` is a `Module.Basis ι ℤ M` indexed
by a finite type `ι`, whose cardinality is the rank of `M`. The isomorphism from the localization
is expressed by `IsLocalization.Away` for the algebra structure induced by the evaluation map
`MvPolynomial.aeval (fun i ↦ AddMonoidAlgebra.of' k M (b i))`, which characterises `k[M]` up to
unique isomorphism with `Localization.Away (∏ i, X i)`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.1
-/

open MvPolynomial

namespace MMP

/-- The exponent map `ℕ^ι → M`, `d ↦ ∑ i, d i • b i`, defined through the coordinates of `b`. -/
private noncomputable def expMap {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : M :=
  b.repr.symm (d.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

private lemma expMap_eq {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) (d : ι →₀ ℕ) :
    expMap b d = ∑ i ∈ d.support, d i • b i := by
  unfold expMap
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

private lemma expMap_injective {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) :
    Function.Injective (expMap b) := by
  intro d d' h
  have := b.repr.symm.injective h
  ext i
  have := congrArg (fun v => v i) this
  simpa using this

private lemma exists_expMap {M ι : Type*} [AddCommGroup M] [Fintype ι] (b : Module.Basis ι ℤ M)
    (m : M) : ∃ (n : ℕ) (d : ι →₀ ℕ), expMap b d = m + n • ∑ i, b i := by
  classical
  refine ⟨∑ i, (b.repr m i).natAbs, Finsupp.equivFunOnFinite.symm fun i =>
    (b.repr m i + ∑ j, ((b.repr m j).natAbs : ℤ)).toNat, ?_⟩
  apply b.repr.injective
  unfold expMap
  rw [LinearEquiv.apply_symm_apply]
  ext i
  simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
  have h1 : |b.repr m i| ≤ ∑ x, |b.repr m x| :=
    Finset.single_le_sum (f := fun x => |b.repr m x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (b.repr m i)
  linarith

private lemma prod_single {k M ι : Type*} [CommSemiring k] [AddCommMonoid M] (s : Finset ι)
    (g : ι → M) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : k))
      = AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single]
    simp

private lemma aeval_monomial_eq {k M ι : Type*} [CommSemiring k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (d : ι →₀ ℕ) (c : k) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (monomial d c)
      = AddMonoidAlgebra.single (expMap b d) c := by
  rw [aeval_monomial, expMap_eq]
  simp only [Finsupp.prod, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single d.support (fun i => d i • b i)]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

private lemma aeval_eq_mapDomain {k M ι : Type*} [CommSemiring k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (p : MvPolynomial ι k) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p
      = AddMonoidAlgebra.mapDomain (expMap b) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have : (monomial d c : MvPolynomial ι k) = AddMonoidAlgebra.single d c := rfl
    rw [aeval_monomial_eq, this]
    simp
  | add p q hp hq => rw [map_add, hp, hq, ← AddMonoidAlgebra.mapDomain_add]

private lemma aeval_injective {k M ι : Type*} [CommSemiring k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) :
    Function.Injective (aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))) := by
  intro p q h
  rw [aeval_eq_mapDomain, aeval_eq_mapDomain] at h
  exact AddMonoidAlgebra.mapDomain_injective (expMap_injective b) h

private lemma aeval_prod_X {k M ι : Type*} [CommSemiring k] [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (∏ i, X i : MvPolynomial ι k)
      = AddMonoidAlgebra.single (∑ i, b i) 1 := by
  rw [map_prod]
  simp only [aeval_X, AddMonoidAlgebra.of'_apply]
  exact prod_single Finset.univ b

private lemma isUnit_single {k M : Type*} [CommSemiring k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.single m (1 : k)) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-m) 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single]
  simp [AddMonoidAlgebra.one_def]

private lemma surj_aux {k M ι : Type*} [CommSemiring k] [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) (z : AddMonoidAlgebra k M) :
    ∃ (n : ℕ) (p : MvPolynomial ι k),
      z * (AddMonoidAlgebra.single (∑ i, b i) (1 : k)) ^ n
        = aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p := by
  classical
  have hs := aeval_prod_X (k := k) b
  induction z using AddMonoidAlgebra.induction_on with
  | add z w hz hw =>
    obtain ⟨n, p, hp⟩ := hz
    obtain ⟨n', p', hp'⟩ := hw
    refine ⟨n + n', p * (∏ i, X i) ^ n' + p' * (∏ i, X i) ^ n, ?_⟩
    simp only [map_add, map_mul, map_pow, hs, ← hp, ← hp']
    ring
  | smul r z hz =>
    obtain ⟨n, p, hp⟩ := hz
    refine ⟨n, C r * p, ?_⟩
    rw [map_mul, aeval_C, ← hp, smul_mul_assoc, Algebra.smul_def]
  | of m =>
    obtain ⟨n, d, hd⟩ := exists_expMap b m
    refine ⟨n, monomial d 1, ?_⟩
    rw [aeval_monomial_eq, hd, AddMonoidAlgebra.single_pow]
    simp [AddMonoidAlgebra.single_mul_single]

/-- **Group algebras of lattices are Laurent polynomial rings.** Let `M` be a free abelian group
with finite basis `b`, and `k` a field. Under the `k`-algebra map
`k[X_i] → k[M]`, `X_i ↦ χ^{b i}`, the group algebra `k[M]` is the localization of the polynomial
ring at the powers of `∏ i, X_i`. Consequently `k[M]` is a Noetherian integrally closed domain. -/
@[mmp "lem_tsr_lib_laurent_normal"]
public theorem isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra
    {k M ι : Type*} [Field k] [AddCommGroup M] [Fintype ι] (b : Module.Basis ι ℤ M) :
    (letI := (aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra;
      IsLocalization.Away (∏ i, X i : MvPolynomial ι k) (AddMonoidAlgebra k M)) ∧
    IsNoetherianRing (AddMonoidAlgebra k M) ∧ IsDomain (AddMonoidAlgebra k M) ∧
      IsIntegrallyClosed (AddMonoidAlgebra k M) := by
  classical
  letI : Algebra (MvPolynomial ι k) (AddMonoidAlgebra k M) :=
    (aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial ι k, algebraMap (MvPolynomial ι k) (AddMonoidAlgebra k M) p
      = aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p := fun p => rfl
  have hloc : IsLocalization.Away (∏ i, X i : MvPolynomial ι k) (AddMonoidAlgebra k M) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [halg, map_pow, aeval_prod_X]
      exact (isUnit_single _).pow n
    · intro z
      obtain ⟨n, p, hp⟩ := surj_aux b z
      refine ⟨(p, ⟨(∏ i, X i) ^ n, n, rfl⟩), ?_⟩
      simp only [halg, map_pow, aeval_prod_X]
      exact hp
    · intro x y h
      exact ⟨1, by rw [aeval_injective b h]⟩
  refine ⟨hloc, ?_⟩
  have hs : (∏ i, X i : MvPolynomial ι k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  exact ⟨IsLocalization.isNoetherianRing
      (Submonoid.powers (∏ i, X i : MvPolynomial ι k)) _ inferInstance,
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (∏ i, X i : MvPolynomial ι k)) _ hle,
    isIntegrallyClosed_of_isLocalization (AddMonoidAlgebra k M) _ hle⟩

end MMP
