module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutMonoid
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.MonoidAlgebraFree

/-!
# The pushout algebra of a weakly semistable cone

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone (`MMP.PointedCone.IsWeaklySemistable`), with
`σ` a strictly convex rational polyhedral cone and monoid `P_σ = σ^∨ ∩ M`, and let `h` be a
`k × k'` matrix of nonnegative integers. The toric morphism `X_φ : X_σ → 𝔸^k` makes `ℂ[P_σ]` a
`ℂ[t_1, …, t_k]`-algebra by `t_j ↦ χ^{φ^* e_j^*}`, and the monomial map
`X_{h^T} : 𝔸^{k'} → 𝔸^k` makes `ℂ[s_1, …, s_{k'}]` one by `t_j ↦ ∏_l s_l^{h_{jl}}`. The rule
`χ^p ⊗ s^c ↦ χ^{[p, c]}` defines an isomorphism of `ℂ`-algebras from
`ℂ[P_σ] ⊗_{ℂ[t]} ℂ[s]` onto the subalgebra `ℂ[P_h]` of the group algebra `ℂ[M_h]` of the pushout
lattice `M_h` (`MMP.pushoutLattice`), where `P_h = {[p, c] : p ∈ P_σ, c ∈ ℕ^{k'}}` is the
pushout monoid (`MMP.pushoutMonoid`).

## Main results

* `MMP.PointedCone.IsWeaklySemistable.exists_algEquiv_tensorProduct_pushoutMonoid`: the
  isomorphism `k[P_σ] ⊗_{k[t]} k[s] ≃ₐ[k] k[P_h]`, `χ^p ⊗ s^c ↦ χ^{[p, c]}`.

## Implementation notes

The field `ℂ` is replaced by an arbitrary commutative semiring `k`, `ℝ` by a linearly ordered
field `𝕜`, the coordinate sets `{1, …, k}` and `{1, …, k'}` by finite types `ι` and `κ`, and the
lattices by a finite free `ℤ`-module `N` and a module `M` paired with it perfectly by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`.

The polynomial rings are `MvPolynomial ι k` and `MvPolynomial κ k`, and `s^c` is
`MvPolynomial.monomial c 1` for `c : κ →₀ ℕ`. The dual vectors `φ^* e_j^*` are a family
`μ : ι → M` with `p (μ j) v = φ v j`. The pullback `X_φ^*` is given as a `k`-algebra homomorphism
`f : MvPolynomial ι k →ₐ[k] k[P_σ]` sending `t_j` to the character `χ^{μ j}`; it is unique, and
its existence says that `μ j ∈ P_σ`. The pullback `X_{h^T}^*` is `MvPolynomial.aeval` at the
monomials `∏_l s_l^{h_{jl}}`. The algebra structures over `MvPolynomial ι k` are the ones
induced by these two maps, and the tensor product carries its `k`-algebra structure from the left
factor. The class `[q, c]` is the image of `(q, c)` under `Submodule.mkQ`, and `k[P_h]` is the
subalgebra `MMP.supportedSubalgebra` of `MMP.pushoutMonoid`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open TensorProduct Matrix

public section

namespace MMP

/-- The tensor product `A ⊗[R] B` maps `k`-algebraically to a commutative `k`-algebra `C`, given a
`k`-algebra map on `A` and a ring map on `B` that agree on `R`. -/
private noncomputable def tensorLift {k R A B C : Type*} [CommSemiring k] [CommSemiring R]
    [CommSemiring A] [CommSemiring B] [CommSemiring C] [Algebra k R] [Algebra k A] [Algebra k C]
    [Algebra R A] [Algebra R B] [IsScalarTower k R A] (ιA : A →ₐ[k] C) (ev : B →+* C)
    (hcomm : ∀ r : R, ιA (algebraMap R A r) = ev (algebraMap R B r)) : A ⊗[R] B →ₐ[k] C :=
  letI : Algebra R C := (ιA.toRingHom.comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap k C x = ιA (algebraMap R A (algebraMap k R x))
    rw [← IsScalarTower.algebraMap_apply]
    exact (ιA.commutes x).symm
  (Algebra.TensorProduct.lift (S := R) (⟨ιA.toRingHom, fun _ => rfl⟩ : A →ₐ[R] C)
    (⟨ev, fun r => (hcomm r).symm⟩ : B →ₐ[R] C) (fun _ _ => Commute.all _ _)).restrictScalars k

/-- Membership in the relation submodule of the pushout lattice is membership in the relation
set. -/
private theorem exists_of_mem_span_relations {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (x : M × (κ → ℤ))
    (hx : x ∈ Submodule.span ℤ
      {x : M × (κ → ℤ) | ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h)}) :
    ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, fun v => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    refine ⟨a + b, fun v => ?_, ?_⟩
    · simp only [Prod.fst_add, map_add, LinearMap.add_apply, ha v, hb v, add_dotProduct]
    · simp only [Prod.snd_add, ha', hb', Matrix.add_vecMul]; abel
  | smul n x _ hx =>
    obtain ⟨a, ha, ha'⟩ := hx
    refine ⟨n • a, fun v => ?_, ?_⟩
    · simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply, ha v, smul_dotProduct, smul_eq_mul]
    · simp only [Prod.smul_snd, ha', Matrix.smul_vecMul, smul_neg]

/-- Two classes `[b, c]`, `[b', c']` with `b, b'` in the base set coincide only if `b = b'`
and `c = c'`. -/
private theorem eq_of_mk_eq_of_mem_baseSet {𝕜 M N ι κ : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (h : Matrix ι κ ℤ) {b b' : M}
    (hb : b ∈ PointedCone.baseSet p σ φ) (hb' : b' ∈ PointedCone.baseSet p σ φ) {c c' : κ → ℤ}
    (he : (Submodule.Quotient.mk (b, c) : pushoutLattice p φ h) = Submodule.Quotient.mk (b', c')) :
    b = b' ∧ c = c' := by
  rw [Submodule.Quotient.eq] at he
  obtain ⟨a, ha, ha'⟩ := exists_of_mem_span_relations p φ h _ he
  have hm' : ∀ v, p (b - b') v = φ v ⬝ᵥ a := fun v => by
    rw [dotProduct_comm]; exact ha v
  have := hws.height_add hσ b' a hm'
  rw [add_sub_cancel, hb.2, hb'.2] at this
  have ha0 : a = 0 := (by simpa using this : 0 = a).symm
  subst ha0
  have hbb : b = b' := by
    have : p (b - b') = 0 := LinearMap.ext fun v => by simpa using ha v
    have h2 : p (b - b') = p 0 := by rw [this]; simp
    exact sub_eq_zero.1 ((LinearMap.IsPerfPair.bijective_left p).1 h2)
  refine ⟨hbb, ?_⟩
  simpa [sub_eq_zero] using ha'

/-- The additive map `m ↦ [m, 0]` from `M` to the pushout lattice. -/
private def inM {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    M →+ pushoutLattice p φ h :=
  AddMonoidHom.mk' (fun m => (Submodule.Quotient.mk (m, 0) : pushoutLattice p φ h)) fun m m' => by
    rw [← Submodule.Quotient.mk_add]; simp

/-- The additive map `c ↦ [0, c]` from `ℕ^κ` to the pushout lattice. -/
private noncomputable def inκ {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    (κ →₀ ℕ) →+ pushoutLattice p φ h :=
  AddMonoidHom.mk' (fun c => (Submodule.Quotient.mk (0, fun l => (c l : ℤ)) :
      pushoutLattice p φ h)) fun c c' => by
    rw [← Submodule.Quotient.mk_add]; congr 1; ext l <;> simp

private theorem inM_add_inκ {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (m : M) (c : κ →₀ ℕ) :
    inM p φ h m + inκ p φ h c =
      (Submodule.Quotient.mk (m, fun l => (c l : ℤ)) : pushoutLattice p φ h) := by
  simp only [inM, inκ, AddMonoidHom.mk'_apply]
  rw [← Submodule.Quotient.mk_add]; simp

/-- The `k`-algebra map `k[M] → k[M_h]` induced by `m ↦ [m, 0]`. -/
private noncomputable def algM (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k (pushoutLattice p φ h) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (inM p φ h)

/-- The `k`-algebra map `k[s_l] → k[M_h]` induced by `c ↦ [0, c]`. -/
private noncomputable def algκ (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) :
    MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (pushoutLattice p φ h) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (inκ p φ h)

private theorem algM_of' (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (q : M) :
    algM k p φ h (AddMonoidAlgebra.of' k M q) =
      AddMonoidAlgebra.single (inM p φ h q) 1 := by
  simp [algM, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]

private theorem algκ_monomial (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (c : κ →₀ ℕ) (a : k) :
    algκ k p φ h (MvPolynomial.monomial c a) =
      AddMonoidAlgebra.single (inκ p φ h c) a := by
  show AddMonoidAlgebra.mapDomain (inκ p φ h) (AddMonoidAlgebra.single c a) = _
  rw [AddMonoidAlgebra.mapDomain_single]

open scoped Classical in
private theorem coeff_algM_mul_algκ (k : Type*) [CommSemiring k] {M N ι κ : Type*}
    [AddCommGroup M] [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (b b₀ : M) (c₀ : κ →₀ ℕ)
    (hinj : ∀ c : κ →₀ ℕ, inM p φ h b + inκ p φ h c = inM p φ h b₀ + inκ p φ h c₀ →
      b = b₀ ∧ c = c₀) (g : MvPolynomial κ k) :
    (algM k p φ h (AddMonoidAlgebra.of' k M b) * algκ k p φ h g).coeff
        (inM p φ h b₀ + inκ p φ h c₀) =
      if b = b₀ then g.coeff c₀ else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [algM_of', algκ_monomial, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial, one_mul]
    by_cases hb : b = b₀
    · by_cases hu : u = c₀
      · subst hb; subst hu; simp
      · have : ¬ (inM p φ h b + inκ p φ h u = inM p φ h b₀ + inκ p φ h c₀) :=
          fun he => hu (hinj u he).2
        rw [if_neg this, if_pos hb, if_neg hu]
    · have : ¬ (inM p φ h b + inκ p φ h u = inM p φ h b₀ + inκ p φ h c₀) :=
        fun he => hb (hinj u he).1
      rw [if_neg this, if_neg hb]
  | add x y hx hy =>
    rw [map_add (algκ k p φ h) x y, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      MvPolynomial.coeff_add]
    split_ifs <;> simp

private theorem coeff_sum_algM_mul_algκ (k : Type*) [CommSemiring k]
    {M N ι κ β : Type*}
    [AddCommGroup M] [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (bm : β → M) (hbm : Function.Injective bm)
    (hinj : ∀ (b b' : β) (c c' : κ →₀ ℕ),
      inM p φ h (bm b) + inκ p φ h c = inM p φ h (bm b') + inκ p φ h c' → b = b' ∧ c = c')
    (g : β →₀ MvPolynomial κ k) (b₀ : β) (c₀ : κ →₀ ℕ) :
    (g.sum (fun b gb => algM k p φ h (AddMonoidAlgebra.of' k M (bm b)) * algκ k p φ h gb)).coeff
      (inM p φ h (bm b₀) + inκ p φ h c₀) = (g b₀).coeff c₀ := by
  classical
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  have h2 : ∀ b ∈ g.support, (algM k p φ h (AddMonoidAlgebra.of' k M (bm b)) *
      algκ k p φ h (g b)).coeff (inM p φ h (bm b₀) + inκ p φ h c₀) =
      if b = b₀ then (g b).coeff c₀ else 0 := by
    intro b _
    rw [coeff_algM_mul_algκ k p φ h (bm b) (bm b₀) c₀ (fun c he => by
      have := hinj b b₀ c c₀ he
      exact ⟨congrArg bm this.1, this.2⟩)]
    simp only [hbm.eq_iff]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  by_cases hb : b₀ ∈ g.support
  · rw [if_pos hb]
  · rw [if_neg hb, Finsupp.notMem_support_iff.1 hb]
    simp

private theorem sum_algM_mul_algκ_injective (k : Type*) [CommSemiring k]
    {M N ι κ β : Type*}
    [AddCommGroup M] [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (bm : β → M) (hbm : Function.Injective bm)
    (hinj : ∀ (b b' : β) (c c' : κ →₀ ℕ),
      inM p φ h (bm b) + inκ p φ h c = inM p φ h (bm b') + inκ p φ h c' → b = b' ∧ c = c')
    (g g' : β →₀ MvPolynomial κ k)
    (hg : g.sum (fun b gb => algM k p φ h (AddMonoidAlgebra.of' k M (bm b)) * algκ k p φ h gb) =
      g'.sum (fun b gb => algM k p φ h (AddMonoidAlgebra.of' k M (bm b)) * algκ k p φ h gb)) :
    g = g' := by
  ext b₀ : 1
  refine MvPolynomial.ext _ _ fun c₀ => ?_
  rw [← coeff_sum_algM_mul_algκ k p φ h bm hbm hinj g b₀ c₀, hg,
    coeff_sum_algM_mul_algκ k p φ h bm hbm hinj g' b₀ c₀]

private theorem prod_X_pow_eq_monomial {k κ : Type*} [CommSemiring k] [Fintype κ] (n : κ → ℕ) :
    ∏ l, MvPolynomial.X (R := k) l ^ n l =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
  simp

private theorem inM_eq_inκ {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    [DecidableEq ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (hh : ∀ j l, 0 ≤ h j l) (μ : ι → M) (hμ : ∀ j v, p (μ j) v = φ v j) (j : ι) (c : κ →₀ ℕ)
    (hc : ∀ l, c l = (h j l).toNat) :
    inM p φ h (μ j) = inκ p φ h c := by
  simp only [inM, inκ, AddMonoidHom.mk'_apply]
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨Pi.single j 1, fun v => ?_, ?_⟩
  · simp [hμ, dotProduct, Pi.single_apply]
  · ext l
    simp [hc, Int.toNat_of_nonneg (hh j l), hh j l, Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem algM_comp_eq (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] [DecidableEq ι] [Fintype κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (hh : ∀ j l, 0 ≤ h j l) (μ : ι → M)
    (hμ : ∀ j v, p (μ j) v = φ v j) (F : MvPolynomial ι k →ₐ[k] AddMonoidAlgebra k M)
    (hF : ∀ j, F (MvPolynomial.X j) = AddMonoidAlgebra.of' k M (μ j)) (r : MvPolynomial ι k) :
    algM k p φ h (F r) = algκ k p φ h
      (MvPolynomial.aeval (fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat) r) := by
  have := MvPolynomial.algHom_ext (f := (algM k p φ h).comp F)
    (g := (algκ k p φ h).comp
      (MvPolynomial.aeval (fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat)))
    (fun j => by
      simp only [AlgHom.comp_apply, hF, MvPolynomial.aeval_X, algM_of',
        prod_X_pow_eq_monomial, algκ_monomial]
      rw [inM_eq_inκ p φ h hh μ hμ j (Finsupp.equivFunOnFinite.symm fun l => (h j l).toNat)
        (fun l => by simp)])
  exact AlgHom.congr_fun this r

private theorem mapDomain_mem_supported {k : Type*} [CommSemiring k] {M M' : Type*} [AddMonoid M]
    [AddMonoid M'] (f : M →+ M') (S : Set M) (T : Set M') (hf : ∀ m ∈ S, f m ∈ T)
    {x : AddMonoidAlgebra k M} (hx : x ∈ AddMonoidAlgebra.supported k k S) :
    AddMonoidAlgebra.mapDomain f x ∈ AddMonoidAlgebra.supported k k T := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hx ⊢
  intro t ht
  rw [AddMonoidAlgebra.coeff_mapDomain] at ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 ht))
  exact hf m (hx hm)

private theorem of'_mem_supportedSubalgebra' {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

private theorem algM_apply (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (x : AddMonoidAlgebra k M) :
    algM k p φ h x = AddMonoidAlgebra.mapDomain (inM p φ h) x := rfl

private theorem algκ_apply (k : Type*) [CommSemiring k] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (x : MvPolynomial κ k) :
    algκ k p φ h x = AddMonoidAlgebra.mapDomain (inκ p φ h) x := rfl

private theorem algM_mem {k : Type*} [CommSemiring k] {𝕜 M N ι κ : Type*} [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (x : supportedSubalgebra k (toricMonoid 𝕜 p σ)) :
    algM k p φ h (x : AddMonoidAlgebra k M) ∈ supportedSubalgebra k (pushoutMonoid 𝕜 p σ φ h) := by
  rw [algM_apply]
  refine mapDomain_mem_supported (inM p φ h) (toricMonoid 𝕜 p σ : Set M) _ ?_ x.2
  intro m hm
  refine ⟨(m, 0), ⟨hm, AddSubmonoid.zero_mem _⟩, ?_⟩
  simp [inM]

private theorem algκ_mem {k : Type*} [CommSemiring k] {𝕜 M N ι κ : Type*} [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (x : MvPolynomial κ k) :
    algκ k p φ h x ∈ supportedSubalgebra k (pushoutMonoid 𝕜 p σ φ h) := by
  rw [algκ_apply]
  refine mapDomain_mem_supported (inκ p φ h) (Set.univ : Set (κ →₀ ℕ)) _ ?_ (by
    rw [AddMonoidAlgebra.mem_supported]; exact Set.subset_univ _)
  intro c _
  refine ⟨(0, fun l => (c l : ℤ)), ⟨AddSubmonoid.zero_mem _, ?_⟩, ?_⟩
  · intro l; exact Nat.cast_nonneg _
  · simp [inκ]

private theorem eq_of_inM_add_inκ_eq {𝕜 M N ι κ : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (h : Matrix ι κ ℤ)
    (b b' : PointedCone.baseSet p σ φ) (c c' : κ →₀ ℕ)
    (he : inM p φ h (b : M) + inκ p φ h c = inM p φ h (b' : M) + inκ p φ h c') :
    b = b' ∧ c = c' := by
  rw [inM_add_inκ, inM_add_inκ] at he
  obtain ⟨h1, h2⟩ := eq_of_mk_eq_of_mem_baseSet hws hσ h b.2 b'.2 he
  refine ⟨Subtype.ext h1, Finsupp.ext fun l => ?_⟩
  have := congr_fun h2 l
  exact_mod_cast this

private theorem exists_algM_mul_algκ_eq_single {k : Type*} [CommSemiring k]
    {𝕜 M N ι κ : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] [Finite κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) {t : pushoutLattice p φ h}
    (ht : t ∈ pushoutMonoid 𝕜 p σ φ h) :
    ∃ (x : supportedSubalgebra k (toricMonoid 𝕜 p σ)) (b : MvPolynomial κ k),
      algM k p φ h (x : AddMonoidAlgebra k M) * algκ k p φ h b = AddMonoidAlgebra.single t 1 := by
  obtain ⟨⟨q, c⟩, hqc, rfl⟩ := AddSubmonoid.mem_map.1 ht
  obtain ⟨hq, hc⟩ := AddSubmonoid.mem_prod.1 hqc
  have hc' : ∀ l, 0 ≤ c l := fun l => AddSubmonoid.mem_nonneg.1 hc l
  refine ⟨⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra' _ hq⟩,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun l => (c l).toNat) 1, ?_⟩
  show algM k p φ h (AddMonoidAlgebra.of' k M q) * _ = _
  rw [algM_of', algκ_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  rw [inM_add_inκ]
  simp only [Submodule.mkQ_apply]
  congr 2
  funext l
  simp [Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (hc' l)]

/-- The pushout algebra, once `k[P_σ]` is known to be free over `k[t]` on the characters of the
base set. -/
private theorem exists_algEquiv_of_basis
    {k : Type*} [CommSemiring k] {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (μ : ι → M) (hμ : ∀ j v, p (μ j) v = φ v j)
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l)
    [Algebra (MvPolynomial ι k) (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))]
    [Algebra (MvPolynomial ι k) (MvPolynomial κ k)]
    [IsScalarTower k (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))]
    (F : MvPolynomial ι k →ₐ[k] AddMonoidAlgebra k M)
    (hA : ∀ r : MvPolynomial ι k, (algebraMap (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) r : AddMonoidAlgebra k M) =
        F r)
    (hF : ∀ j, F (MvPolynomial.X j) = AddMonoidAlgebra.of' k M (μ j))
    (hB : ∀ r, algebraMap (MvPolynomial ι k) (MvPolynomial κ k) r =
      MvPolynomial.aeval (fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat) r)
    (Bs : Module.Basis (PointedCone.baseSet p σ φ) (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))
    (hBs : ∀ b, (Bs b : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M b) :
    ∃ Φ : (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⊗[MvPolynomial ι k]
        MvPolynomial κ k) ≃ₐ[k] supportedSubalgebra k (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h),
      ∀ (x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) (q : M)
        (c : κ →₀ ℕ), (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M q →
        (Φ (x ⊗ₜ MvPolynomial.monomial c 1) : AddMonoidAlgebra k (pushoutLattice p φ h)) =
          AddMonoidAlgebra.of' k (pushoutLattice p φ h)
            (Submodule.Quotient.mk (q, fun l => (c l : ℤ))) := by
  classical
  let ιA : (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) →ₐ[k]
      AddMonoidAlgebra k (pushoutLattice p φ h) :=
    (algM k p φ h).comp (Subalgebra.val _)
  have hcomm : ∀ r : MvPolynomial ι k, ιA (algebraMap (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) r) =
      (algκ k p φ h).toRingHom (algebraMap (MvPolynomial ι k) (MvPolynomial κ k) r) := by
    intro r
    simp only [ιA, AlgHom.comp_apply, Subalgebra.coe_val, hA, hB, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact algM_comp_eq k p φ h hh μ hμ F hF r
  let Φ0 := tensorLift ιA (algκ k p φ h).toRingHom hcomm
  have hΦ0 : ∀ (a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (b : MvPolynomial κ k), Φ0 (a ⊗ₜ b) = algM k p φ h (a : AddMonoidAlgebra k M) * algκ k p φ h b :=
    fun a b => rfl
  have hmem : ∀ z, Φ0 z ∈ supportedSubalgebra k (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hΦ0]
      exact Subalgebra.mul_mem _ (algM_mem p _ φ h a) (algκ_mem p _ φ h b)
    | add x y hx hy =>
      rw [map_add]; exact Subalgebra.add_mem _ hx hy
  let Φ1 := Φ0.codRestrict _ hmem
  have hinj : Function.Injective Φ1 := by
    have hsum : ∀ z, (TensorProduct.equivFinsuppOfBasisLeft Bs z).sum (fun b gb =>
        algM k p φ h (AddMonoidAlgebra.of' k M ((b : PointedCone.baseSet p σ φ) : M)) *
          algκ k p φ h gb) = Φ0 z := by
      intro z
      conv_rhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft Bs).symm_apply_apply z,
        TensorProduct.equivFinsuppOfBasisLeft_symm_apply, map_finsuppSum]
      refine Finsupp.sum_congr fun b _ => ?_
      rw [hΦ0, hBs]
    intro z z' hzz
    have hzz' : Φ0 z = Φ0 z' := congrArg Subtype.val hzz
    refine (TensorProduct.equivFinsuppOfBasisLeft Bs).injective ?_
    refine sum_algM_mul_algκ_injective k p φ h
      (fun b : PointedCone.baseSet p σ φ => (b : M)) Subtype.val_injective
      (eq_of_inM_add_inκ_eq hws hσ h) _ _ (by rw [hsum, hsum, hzz'])
  have hsurj : Function.Surjective Φ1 := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range Φ0.toLinearMap := by
      have hy'' : y ∈ AddMonoidAlgebra.supported k k
          ((pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h : AddSubmonoid _) : Set _) := hy
      have : AddMonoidAlgebra.supported k k
          ((pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h : AddSubmonoid _) : Set _) ≤
          LinearMap.range Φ0.toLinearMap := by
        rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨x, b, hxb⟩ := exists_algM_mul_algκ_eq_single (k := k) p _ φ h ht
        exact ⟨x ⊗ₜ b, (hΦ0 x b).trans hxb⟩
      exact this hy''
    obtain ⟨z, hz⟩ := hy'
    exact ⟨z, Subtype.ext hz⟩
  refine ⟨AlgEquiv.ofBijective Φ1 ⟨hinj, hsurj⟩, ?_⟩
  intro x q c hx
  show Φ0 (x ⊗ₜ MvPolynomial.monomial c 1) = _
  rw [hΦ0, hx, algM_of', algκ_monomial, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.of'_apply, inM_add_inκ]

/-- **The pushout algebra.** Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient
and rational polyhedral, let `μ j = φ^* e_j^*`, and let `h` be a matrix with nonnegative integer
entries. Make `k[P_σ]` an algebra over `k[t_j : j ∈ ι]` through the pullback `f = X_φ^*`,
`t_j ↦ χ^{μ j}`, and `k[s_l : l ∈ κ]` one through `X_{h^T}^*`, `t_j ↦ ∏_l s_l^{h_{jl}}`. Then there
is an isomorphism of `k`-algebras `Φ : k[P_σ] ⊗_{k[t]} k[s] ≃ₐ[k] k[P_h]` onto the subalgebra
`k[P_h]` of `k[M_h]` with `Φ (χ^q ⊗ s^c) = χ^{[q, c]}` for all characters `χ^q ∈ k[P_σ]` and all
`c ∈ ℕ^κ`. -/
@[mmp "lem_tsr_ws_pushout_domain"]
public theorem PointedCone.IsWeaklySemistable.exists_algEquiv_tensorProduct_pushoutMonoid
    {k : Type*} [CommSemiring k] {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι] [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (μ : ι → M)
    (hμ : ∀ j v, p (μ j) v = φ v j)
    (f : MvPolynomial ι k →ₐ[k] supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hf : ∀ j, (f (MvPolynomial.X j) : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M (μ j))
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l) :
    letI : Algebra (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      f.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial ι k) (MvPolynomial κ k) :=
      (MvPolynomial.aeval fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat).toRingHom.toAlgebra
    haveI : IsScalarTower k (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    ∃ Φ : (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⊗[MvPolynomial ι k]
        MvPolynomial κ k) ≃ₐ[k] supportedSubalgebra k (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h),
      ∀ (x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) (q : M)
        (c : κ →₀ ℕ), (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M q →
        (Φ (x ⊗ₜ MvPolynomial.monomial c 1) : AddMonoidAlgebra k (pushoutLattice p φ h)) =
          AddMonoidAlgebra.of' k (pushoutLattice p φ h)
            (Submodule.Quotient.mk (q, fun l => (c l : ℤ))) := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · haveI : Subsingleton (AddMonoidAlgebra k M) :=
      ⟨fun a b => AddMonoidAlgebra.ext (Finsupp.ext fun m => Subsingleton.elim _ _)⟩
    haveI : Subsingleton (AddMonoidAlgebra k (pushoutLattice p φ h)) :=
      ⟨fun a b => AddMonoidAlgebra.ext (Finsupp.ext fun m => Subsingleton.elim _ _)⟩
    haveI : Subsingleton (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (supportedSubalgebra k
        (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    letI : Algebra (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      f.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial ι k) (MvPolynomial κ k) :=
      (MvPolynomial.aeval fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat).toRingHom.toAlgebra
    haveI : IsScalarTower k (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    haveI : Subsingleton (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⊗[MvPolynomial ι k]
        MvPolynomial κ k) :=
      subsingleton_of_zero_eq_one (by
        rw [← map_zero (algebraMap (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⊗[MvPolynomial ι k]
            MvPolynomial κ k)),
          ← map_one (algebraMap (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ⊗[MvPolynomial ι k]
            MvPolynomial κ k)), Subsingleton.elim (0 : supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) 1])
    refine ⟨AlgEquiv.ofRingEquiv (f := ⟨⟨(fun _ => 0), (fun _ => 0), fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _⟩) (fun _ => Subsingleton.elim _ _),
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  · have hμσ : ∀ j, μ j ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
      intro j
      have h1 := (f (MvPolynomial.X j)).2
      have h2 : (f (MvPolynomial.X j) : AddMonoidAlgebra k M) ∈
          AddMonoidAlgebra.supported k k
            ((toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : AddSubmonoid M) : Set M) := h1
      rw [hf j, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
        AddMonoidAlgebra.coeff_single] at h2
      exact h2 (by simp)
    obtain rfl : f = MvPolynomial.aeval fun j =>
        (⟨AddMonoidAlgebra.of' k M (μ j), of'_mem_supportedSubalgebra' _ (hμσ j)⟩ :
          supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      MvPolynomial.algHom_ext fun j => Subtype.ext (by rw [MvPolynomial.aeval_X]; exact hf j)
    obtain ⟨Bs, hBs⟩ := hws.exists_basis_baseSet (k := k) hσ hσs μ hμ hμσ
    letI : Algebra (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      (MvPolynomial.aeval fun j =>
        (⟨AddMonoidAlgebra.of' k M (μ j), of'_mem_supportedSubalgebra' _ (hμσ j)⟩ :
          supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))).toRingHom.toAlgebra
    letI : Algebra (MvPolynomial ι k) (MvPolynomial κ k) :=
      (MvPolynomial.aeval fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat).toRingHom.toAlgebra
    haveI : IsScalarTower k (MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
      IsScalarTower.of_algebraMap_eq fun x => (AlgHom.commutes _ x).symm
    exact exists_algEquiv_of_basis hws hσ μ hμ hh
      ((Subalgebra.val _).comp (MvPolynomial.aeval fun j =>
        (⟨AddMonoidAlgebra.of' k M (μ j), of'_mem_supportedSubalgebra' _ (hμσ j)⟩ :
          supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
      (fun r => rfl) (fun j => by simp) (fun r => rfl) Bs hBs

end MMP

end
