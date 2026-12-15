module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BaseSetDecomposition

/-!
# The monoid algebra of a weakly semistable cone is free over the base

Let `N` be a lattice with dual lattice `M`, let `σ` be a cone in `N_ℝ = N ⊗ ℝ`, and let
`φ : N → ℤ^n` be a homomorphism such that `(σ, φ)` is a weakly semistable cone
(`PointedCone.IsWeaklySemistable`). Let `P_σ = σ^∨ ∩ M` be the monoid of lattice points of the dual
cone, `χ^m` the character of `m ∈ M`, `X_σ = Spec ℂ[P_σ]` the affine toric variety, and
`B_σ = {m ∈ P_σ : height(m) = 0}` the base set of `(σ, φ)` (`PointedCone.baseSet`), where `height`
is `PointedCone.height`. With `e_j^*` the coordinate functions on `ℤ^n`, the toric morphism
`X_φ : X_σ → 𝔸^n` makes `ℂ[P_σ]` an algebra over `ℂ[t_1, …, t_n]` by `t_j ↦ χ^{φ^* e_j^*}`. Every
`q ∈ P_σ` is uniquely `b + φ^* a` with `b ∈ B_σ` and `a ∈ ℕ^n`, and the monomial
`t^a = t_1^{a_1} ⋯ t_n^{a_n}` satisfies `t^a χ^b = χ^{b + φ^* a}`, so the characters `χ^b`,
`b ∈ B_σ`, form a basis of `ℂ[P_σ]` as a `ℂ[t_1, …, t_n]`-module.

## Main results

* `PointedCone.IsWeaklySemistable.exists_basis_baseSet`: for a weakly semistable cone
  `(σ, φ)` with `σ` salient and rational polyhedral, the monoid algebra of `P_σ` over a
  commutative semiring has a basis over the polynomial ring in `n` variables whose vectors are
  the characters `χ^b`, `b ∈ B_σ`.

## Implementation notes

The field `ℂ` is replaced by an arbitrary commutative semiring `k`, `ℝ` by a linearly ordered
field `𝕜`, the coordinates `{1, …, n}` by a finite type `ι`, and the lattices by a finite free
`ℤ`-module `N` and a module `M` paired with it perfectly by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`.

The polynomial ring `k[t_1, …, t_n]` is `MvPolynomial ι k`, the coordinate ring of `𝔸^n`, and the
algebra structure on `k[P_σ] = supportedSubalgebra k P_σ` is the pullback along `X_φ`, namely
`MvPolynomial.aeval` at the characters `χ^{φ^* e_j^*}`. The toric morphism `toricMorphism` to
`X_{𝕜^n_{≥0}} = Spec k[ℕ^n]` induces the same ring homomorphism after the identification
`k[ℕ^n] ≅ MvPolynomial ι k`, `χ^{e_j^*} ↦ t_j`.

The dual vectors `φ^* e_j^* ∈ M` are a family `μ : ι → M` with `p (μ j) v = φ v j`; for
`M = Module.Dual ℤ N` and `p = LinearMap.id` one takes `μ j = LinearMap.proj j ∘ₗ φ`. Their
membership in `P_σ`, which is the condition `φ_𝕜(σ) ⊆ 𝕜^n_{≥0}`, is a hypothesis, so that the
characters `χ^{μ j}` lie in `k[P_σ]`. The basis vectors are compared with the characters
`χ^b = AddMonoidAlgebra.of' k M b` in the ambient group algebra `k[M]`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open TensorProduct

public section

namespace MMP

private theorem of'_mem_supportedSubalgebra {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

private noncomputable def chi (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (q : P) : supportedSubalgebra k P :=
  ⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra P q.2⟩

private theorem chi_linearIndependent (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) : LinearIndependent k (chi k P) := by
  refine LinearIndependent.of_comp (supportedSubalgebra k P).val.toLinearMap ?_
  have := (AddMonoidAlgebra.basis M k).linearIndependent.comp (fun q : P => (q : M))
    Subtype.val_injective
  convert this using 1
  ext q : 1
  simp [chi, AddMonoidAlgebra.of'_apply]

private theorem chi_span (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) : ⊤ ≤ Submodule.span k (Set.range (chi k P)) := by
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ AddMonoidAlgebra.supported k k (P : Set M) := hx
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx'
  have : x ∈ (Submodule.span k (Set.range (chi k P))).map
      (supportedSubalgebra k P).val.toLinearMap := by
    rw [Submodule.map_span]
    convert hx' using 2
    ext y
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, q.2, by simp [chi, AddMonoidAlgebra.of'_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, by simp [chi, AddMonoidAlgebra.of'_apply]⟩
  obtain ⟨y, hy, hyx⟩ := this
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [this] at hy

private noncomputable def chiBasis (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) : Module.Basis P k (supportedSubalgebra k P) :=
  Module.Basis.mk (chi_linearIndependent k P) (chi_span k P)

private theorem chiBasis_apply (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (q : P) : chiBasis k P q = chi k P q := by
  simp [chiBasis]

private theorem coe_prod_chi_pow {k : Type*} [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {ι : Type*} (μ : ι → M) (hμ : ∀ j, μ j ∈ P) (a : ι →₀ ℕ) :
    ((a.prod fun j n => (chi k P ⟨μ j, hμ j⟩) ^ n : supportedSubalgebra k P) :
      AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M (a.sum fun j n => n • μ j) := by
  classical
  rw [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, ih, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.single_mul_single, mul_one]
    simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]

/-- Abstract form of freeness: if the monoid `P` is in bijection with `β × ℕ^ι` by
`(b, a) ↦ β' b + ∑ a j • μ j`, and `X j` acts as the character `χ^{μ j}`, then `k[P]` is free over
`k[X_j]` on the characters `χ^{β' b}`. -/
private theorem exists_basis_of_equiv {k : Type*} [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {ι β : Type*} (μ : ι → M) (hμ : ∀ j, μ j ∈ P) (β' : β → M)
    (hβ : ∀ b, β' b ∈ P) (e : β × (ι →₀ ℕ) ≃ P)
    (he : ∀ x, (e x : M) = β' x.1 + x.2.sum fun j n => n • μ j)
    [Algebra (MvPolynomial ι k) (supportedSubalgebra k P)]
    [IsScalarTower k (MvPolynomial ι k) (supportedSubalgebra k P)]
    (halg : ∀ j, algebraMap (MvPolynomial ι k) (supportedSubalgebra k P) (MvPolynomial.X j) =
      chi k P ⟨μ j, hμ j⟩) :
    ∃ B : Module.Basis β (MvPolynomial ι k) (supportedSubalgebra k P),
      ∀ b, (B b : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M (β' b) := by
  classical
  set F : (β →₀ MvPolynomial ι k) →ₗ[MvPolynomial ι k] supportedSubalgebra k P :=
    Finsupp.linearCombination (MvPolynomial ι k) fun b => chi k P ⟨β' b, hβ b⟩ with hF
  have hmono : ∀ (b : β) (a : ι →₀ ℕ),
      F (Finsupp.single b (MvPolynomial.monomial a 1)) = chi k P (e (b, a)) := by
    intro b a
    rw [hF, Finsupp.linearCombination_single, Algebra.smul_def]
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    have h1 : algebraMap (MvPolynomial ι k) (supportedSubalgebra k P)
        (MvPolynomial.monomial a 1) = a.prod fun j n => (chi k P ⟨μ j, hμ j⟩) ^ n := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, halg]
    rw [h1, coe_prod_chi_pow P μ hμ a]
    simp only [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one,
      he, add_comm]
  have hbij : Function.Bijective F := by
    let bV : Module.Basis (Σ _ : β, ι →₀ ℕ) k (β →₀ MvPolynomial ι k) :=
      Finsupp.basis fun _ => MvPolynomial.basisMonomials ι k
    let eσ : (Σ _ : β, ι →₀ ℕ) ≃ P := (Equiv.sigmaEquivProd β (ι →₀ ℕ)).trans e
    let g := bV.equiv (chiBasis k P) eσ
    have : F.restrictScalars k = g.toLinearMap := by
      refine bV.ext fun ⟨b, a⟩ => ?_
      simp only [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, g, Module.Basis.equiv_apply]
      rw [chiBasis_apply, show bV ⟨b, a⟩ = Finsupp.single b (MvPolynomial.monomial a 1) by
        simp [bV, Finsupp.coe_basis, MvPolynomial.coe_basisMonomials]]
      exact hmono b a
    have hg : ⇑F = ⇑g := by
      have := congrArg (fun f : (β →₀ MvPolynomial ι k) →ₗ[k] _ => (⇑f)) this
      simpa using this
    rw [hg]
    exact g.bijective
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective F hbij).symm, fun b => ?_⟩
  rw [Module.Basis.coe_ofRepr]
  simp [hF, chi]

/-- **Freeness over the base.** Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N`
salient and rational polyhedral, and let `μ j = φ^* e_j^* ∈ P_σ`. Make `k[P_σ]` an algebra over
`k[t_j : j ∈ ι]` by `t_j ↦ χ^{μ j}`. Then `k[P_σ]` is a free `k[t]`-module with a basis indexed by
the base set `B_σ`, whose vector at `b` is the character `χ^b`. -/
@[mmp "lem_tsr_ws_free"]
public theorem PointedCone.IsWeaklySemistable.exists_basis_baseSet
    {k : Type*} [CommSemiring k] {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (μ : ι → M)
    (hμ : ∀ j v, p (μ j) v = φ v j)
    (hμσ : ∀ j, μ j ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
    letI : Algebra (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      (MvPolynomial.aeval fun j =>
        (⟨AddMonoidAlgebra.of' k M (μ j), by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 (hμσ j))⟩ :
          supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))).toRingHom.toAlgebra
    ∃ B : Module.Basis (PointedCone.baseSet p σ φ) (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))),
      ∀ b, (B b : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M b := by
  classical
  letI inst : Algebra (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    (MvPolynomial.aeval fun j => chi k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⟨μ j, hμσ j⟩
      ).toRingHom.toAlgebra
  have hφstar : ∀ (a : ι → ℤ) (v : N), p (∑ j, a j • μ j) v = φ v ⬝ᵥ a := by
    intro a v
    simp [map_sum, hμ, dotProduct, mul_comm]
  obtain ⟨e, he, -⟩ := hws.exists_equiv_baseSet_prod hσ hσs hφstar
  let e' : PointedCone.baseSet p σ φ × (ι →₀ ℕ) ≃ ↥(toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    (Equiv.prodCongr (Equiv.refl _) Finsupp.equivFunOnFinite.symm).symm.trans e
  haveI : IsScalarTower k (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (AlgHom.commutes (MvPolynomial.aeval (R := k) fun j =>
        chi k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⟨μ j, hμσ j⟩) x).symm
  refine exists_basis_of_equiv (k := k) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) μ hμσ
    (fun b : PointedCone.baseSet p σ φ => (b : M)) (fun b => b.2.1) e' ?_ ?_
  · rintro ⟨b, a⟩
    show ((e (b, ⇑a) : ↥(toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) : M) = _
    rw [he, Finsupp.sum_fintype _ _ (fun j => zero_smul ℕ (μ j))]
    simp
  · intro j
    exact MvPolynomial.aeval_X _ j

end MMP

end
