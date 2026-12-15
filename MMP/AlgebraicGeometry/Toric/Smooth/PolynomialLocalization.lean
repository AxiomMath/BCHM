module
public import MMP.Analysis.Convex.RationalCone.HullBasisToricMonoid
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The affine toric variety of a smooth cone

Let `e₁, …, eₙ` be a basis of the lattice `N`, with dual basis `e₁*, …, eₙ*` of
`M = Hom_ℤ(N, ℤ)`, and let `σ = cone(e₁, …, e_r)`. The monoid `P_σ = σ^∨ ∩ M` consists of the
combinations `∑ aᵢ eᵢ*` with `aᵢ ≥ 0` for `i ≤ r`, so it is freely generated as a monoid by
`e₁*, …, e_r*, ±e_{r+1}*, …, ±eₙ*`. Consequently the `k`-algebra map
`k[x₁, …, x_r, x_{r+1}^{±1}, …, xₙ^{±1}] → k[P_σ]`, `xᵢ ↦ χ^{eᵢ*}`, is an isomorphism, and the
affine toric variety `X_σ = Spec k[P_σ]` is `𝔸^r × 𝔾_m^{n-r}`.

## Main results

* `isLocalization_away_prod_X_toricMonoid_hull_basis`: under `xᵢ ↦ χ^{eᵢ*}`, the semigroup algebra
  `k[P_σ]` is the localization of `k[xᵢ : i ∈ ι]` at the powers of `∏_{i ∉ s} xᵢ`.

## Implementation notes

The basis is indexed by an arbitrary finite type `ι` and the generators of `σ` by a finite set
`s ⊆ ι`; the cone `cone(e₁, …, e_r)` is the case `ι = Fin n`, `s = {i | i < r}`. The lattice pair
`(N, M)` is the evaluation pairing `LinearMap.id` on `Module.Dual ℤ N`, the dual basis is
`Module.Basis.dualBasis`, and the real numbers are replaced by any strictly ordered commutative
ring `𝕜`. The statement holds over any commutative coefficient ring `k`.

The ring `k[x₁, …, x_r, x_{r+1}^{±1}, …, xₙ^{±1}]` is the localization of the polynomial ring
`MvPolynomial ι k` away from `∏_{i ∉ s} xᵢ`. That the map from it is an isomorphism is expressed
by `IsLocalization.Away` for the algebra structure on `k[P_σ]` induced by
`MvPolynomial.aeval (fun i ↦ χ^{eᵢ*})`, which characterises `k[P_σ]` up to unique isomorphism
with `Localization.Away (∏_{i ∉ s} xᵢ)`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Example 1.2.21
* W. Fulton, *Introduction to Toric Varieties*, §2.1
-/

open TensorProduct MvPolynomial

public section

namespace MMP

/-- The exponent map `ℕ^ι → M`, `d ↦ ∑ i, d i • b i`, defined through the coordinates of `b`. -/
private noncomputable def expMapAux {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : M :=
  b.repr.symm (d.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

private lemma expMapAux_eq {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : expMapAux b d = ∑ i ∈ d.support, d i • b i := by
  unfold expMapAux
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

private lemma expMapAux_injective {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) :
    Function.Injective (expMapAux b) := by
  intro d d' h
  have := b.repr.symm.injective h
  ext i
  have := congrArg (fun v => v i) this
  simpa using this

private lemma prod_single_aux {k M ι : Type*} [CommRing k] [AddCommMonoid M] (s : Finset ι)
    (g : ι → M) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : k))
      = AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single]
    simp

private lemma aeval_monomial_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (d : ι →₀ ℕ) (c : k) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (monomial d c)
      = AddMonoidAlgebra.single (expMapAux b d) c := by
  rw [aeval_monomial, expMapAux_eq]
  simp only [Finsupp.prod, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single_aux d.support (fun i => d i • b i)]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

private lemma aeval_eq_mapDomain_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (p : MvPolynomial ι k) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p
      = AddMonoidAlgebra.mapDomain (expMapAux b) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have : (monomial d c : MvPolynomial ι k) = AddMonoidAlgebra.single d c := rfl
    rw [aeval_monomial_aux, this]
    simp
  | add p q hp hq => rw [map_add, hp, hq, ← AddMonoidAlgebra.mapDomain_add]

private lemma aeval_injective_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) :
    Function.Injective (aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))) := by
  intro p q h
  rw [aeval_eq_mapDomain_aux, aeval_eq_mapDomain_aux] at h
  exact AddMonoidAlgebra.mapDomain_injective (expMapAux_injective b) h

private lemma aeval_prod_X_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (t : Finset ι) :
    aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (∏ i ∈ t, X i : MvPolynomial ι k)
      = AddMonoidAlgebra.single (∑ i ∈ t, b i) 1 := by
  rw [map_prod]
  simp only [aeval_X, AddMonoidAlgebra.of'_apply]
  exact prod_single_aux t b

private lemma single_mem_supportedSubalgebra {k M : Type*} [CommRing k] [AddMonoid M]
    (P : AddSubmonoid M) {m : M} (hm : m ∈ P) (c : k) :
    AddMonoidAlgebra.single m c ∈ supportedSubalgebra k P := by
  classical
  show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
  rw [AddMonoidAlgebra.mem_supported]
  intro x hx
  rw [Finset.mem_coe, AddMonoidAlgebra.coeff_single] at hx
  have := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton] at this
  subst this
  exact hm

private lemma exists_expMapAux {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) (s : Finset ι) (a : ι → ℤ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ (n : ℕ) (d : ι →₀ ℕ),
      expMapAux b d = ∑ i, a i • b i + n • ∑ i ∈ sᶜ, b i := by
  refine ⟨∑ i, (a i).natAbs, Finsupp.equivFunOnFinite.symm fun i =>
    (a i + if i ∈ s then 0 else ((∑ j, (a j).natAbs : ℕ) : ℤ)).toNat, ?_⟩
  apply b.repr.injective
  unfold expMapAux
  rw [LinearEquiv.apply_symm_apply]
  ext j
  have h1 : |a j| ≤ ∑ x, |a x| :=
    Finset.single_le_sum (f := fun x => |a x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 := neg_abs_le (a j)
  have h3 : (∑ x, |a x|) = ((∑ j, (a j).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Int.natCast_natAbs]
  by_cases hj : j ∈ s
  · have := ha j hj
    simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply, hj, this]
  · simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply, hj, Finset.sum_ite_eq']
    omega

/-- The localization statement for an abstract algebra map `φ` with prescribed values on the
variables. -/
private theorem isLocalization_away_aux {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ M) (s : Finset ι) (P : AddSubmonoid M)
    (hP : ∀ m, m ∈ P ↔ ∃ a : ι → ℤ, (∀ i ∈ s, 0 ≤ a i) ∧ m = ∑ i, a i • b i)
    (φ : MvPolynomial ι k →ₐ[k] supportedSubalgebra k P)
    (hφ : ∀ i, (φ (X i) : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M (b i)) :
    letI := φ.toRingHom.toAlgebra
    IsLocalization.Away (∏ i ∈ sᶜ, X i : MvPolynomial ι k) (supportedSubalgebra k P) := by
  classical
  letI : Algebra (MvPolynomial ι k) (supportedSubalgebra k P) := φ.toRingHom.toAlgebra
  have hval : ∀ p, (φ p : AddMonoidAlgebra k M)
      = aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i)) p := by
    intro p
    have : (Subalgebra.val _).comp φ
        = aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i)) :=
      MvPolynomial.algHom_ext (fun i => by simpa [aeval_X] using hφ i)
    exact AlgHom.congr_fun this p
  have halg : ∀ p : MvPolynomial ι k, algebraMap (MvPolynomial ι k) (supportedSubalgebra k P) p
      = φ p := fun p => rfl
  set m0 : M := ∑ i ∈ sᶜ, b i with hm0
  have hm0P : m0 ∈ P := by
    rw [hP]
    refine ⟨fun i => if i ∈ s then 0 else 1, fun i hi => by simp [hi], ?_⟩
    have : ∀ i, (if i ∈ s then (0 : ℤ) else 1) • b i = if i ∈ sᶜ then b i else 0 := by
      intro i; by_cases h : i ∈ s <;> simp [h]
    simp only [this]
    rw [Finset.sum_ite_mem, hm0]
    simp
  have hnm0P : -m0 ∈ P := by
    rw [hP]
    refine ⟨fun i => if i ∈ s then 0 else -1, fun i hi => by simp [hi], ?_⟩
    have : ∀ i, (if i ∈ s then (0 : ℤ) else -1) • b i = if i ∈ sᶜ then -b i else 0 := by
      intro i; by_cases h : i ∈ s <;> simp [h]
    simp only [this]
    rw [Finset.sum_ite_mem, hm0, ← Finset.sum_neg_distrib]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [halg, map_pow]
    refine IsUnit.pow _ ?_
    refine isUnit_iff_exists_inv.2
      ⟨⟨AddMonoidAlgebra.single (-m0) 1, single_mem_supportedSubalgebra P hnm0P 1⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hval, aeval_prod_X_aux, ← hm0, AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  · intro z
    have hs : aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i))
        (∏ i ∈ sᶜ, X i : MvPolynomial ι k) = AddMonoidAlgebra.single m0 1 :=
      aeval_prod_X_aux b sᶜ
    have key : ∀ x ∈ Submodule.span k ((fun m => (AddMonoidAlgebra.single m 1 :
        AddMonoidAlgebra k M)) '' (P : Set M)),
        ∃ (n : ℕ) (p : MvPolynomial ι k), x * (AddMonoidAlgebra.single m0 (1 : k)) ^ n
          = aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i)) p := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        obtain ⟨a, ha, rfl⟩ := (hP m).1 hm
        obtain ⟨n, d, hd⟩ := exists_expMapAux b s a ha
        refine ⟨n, monomial d 1, ?_⟩
        rw [aeval_monomial_aux, hd, AddMonoidAlgebra.single_pow]
        simp [AddMonoidAlgebra.single_mul_single, hm0]
      | zero => exact ⟨0, 0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨n, p, hp⟩ := hx
        obtain ⟨n', p', hp'⟩ := hy
        refine ⟨n + n', p * (∏ i ∈ sᶜ, X i) ^ n' + p' * (∏ i ∈ sᶜ, X i) ^ n, ?_⟩
        simp only [map_add, map_mul, map_pow, hs, ← hp, ← hp']
        ring
      | smul r x _ hx =>
        obtain ⟨n, p, hp⟩ := hx
        refine ⟨n, C r * p, ?_⟩
        rw [map_mul, aeval_C, ← hp, smul_mul_assoc, Algebra.smul_def]
    have hz : (z : AddMonoidAlgebra k M) ∈ Submodule.span k ((fun m =>
        (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra k M)) '' (P : Set M)) := by
      rw [← AddMonoidAlgebra.supported_eq_span_single]; exact z.2
    obtain ⟨n, p, hp⟩ := key _ hz
    refine ⟨(p, ⟨(∏ i ∈ sᶜ, X i) ^ n, n, rfl⟩), ?_⟩
    show z * φ ((∏ i ∈ sᶜ, X i) ^ n) = φ p
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hval, hval, map_pow, hs]
    exact hp
  · intro x y h
    refine ⟨1, ?_⟩
    have h' : φ x = φ y := h
    have h'' := congrArg (fun z : supportedSubalgebra k P => (z : AddMonoidAlgebra k M)) h'
    simp only [hval] at h''
    rw [aeval_injective_aux b h'']

/-- **The affine toric variety of a smooth cone.** Let `b` be a basis of the lattice `N`, `s` a
finite set of indices and `σ` the cone generated by the vectors `1 ⊗ₜ b i`, `i ∈ s`. Under the
`k`-algebra map `k[xᵢ : i ∈ ι] → k[P_σ]`, `xᵢ ↦ χ^{b.dualBasis i}`, the semigroup algebra
`k[P_σ]` is the localization of the polynomial ring at the powers of `∏_{i ∉ s} xᵢ`; that is,
`k[P_σ] ≅ k[xᵢ : i ∈ s][xⱼ^{±1} : j ∉ s]`. -/
@[mmp "lem_tsr_smooth_toric_variety"]
public theorem isLocalization_away_prod_X_toricMonoid_hull_basis
    {k 𝕜 N ι : Type*} [CommRing k] [CommRing 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ N) (s : Finset ι) :
    letI := (aeval (R := k) fun i ↦
      (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = b.dualBasis i ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : 𝕜) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩ :
        supportedSubalgebra k
          (toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (_root_.PointedCone.hull 𝕜 ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' ↑s) :
              Set (𝕜 ⊗[ℤ] N))))).toRingHom.toAlgebra
    IsLocalization.Away (∏ i ∈ sᶜ, X i : MvPolynomial ι k)
      (supportedSubalgebra k
        (toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          (_root_.PointedCone.hull 𝕜 ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' ↑s) :
            Set (𝕜 ⊗[ℤ] N)))) := by
  refine isLocalization_away_aux b.dualBasis s _ ?_ _ (fun i => by simp)
  intro m
  have := coe_toricMonoid_hull_basis (𝕜 := 𝕜) b (↑s : Set ι)
  exact Set.ext_iff.1 this m

end MMP

end
