module
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.PushoutAlgebra
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutMonoidSaturated

/-!
# Toric base change of a weakly semistable cone

Let `σ` be a cone and `φ : N → ℤ^k` a map such that `(σ, φ)` is weakly semistable in the sense of
`PointedCone.IsWeaklySemistable`, and let `h` be a `k × k'` matrix of nonnegative integers, with
pushout dual `N_h = {(n, c) : φ(n) = h^T(c)}`, projections `π_N : N_h → N` and
`φ_h : N_h → ℤ^{k'}`, and pushout cone `σ_h ⊆ (N_h)_ℝ`. The four toric morphisms
`X_{π_N} : X_{σ_h} → X_σ`, `X_{φ_h} : X_{σ_h} → 𝔸^{k'}`, `X_φ : X_σ → 𝔸^k` and
`X_{h^T} : 𝔸^{k'} → 𝔸^k` form a commutative square, since `φ ∘ π_N = h^T ∘ φ_h` on `N_h`, and this
square is cartesian: `(X_{π_N}, X_{φ_h}) : X_{σ_h} → X_σ ×_{𝔸^k} 𝔸^{k'}` is an isomorphism. On
coordinate rings it is the isomorphism `ℂ[P_σ] ⊗_{ℂ[t]} ℂ[s] ≅ ℂ[P_h] = ℂ[P_{σ_h}]`,
`χ^p ⊗ s^c ↦ χ^{[p, c]}`.

## Main results

* `PointedCone.IsWeaklySemistable.isPullback_toricMorphism_pushoutCone`: the square of toric
  morphisms `X_{σ_h} → X_σ`, `X_{σ_h} → 𝔸^{k'}`, `X_σ → 𝔸^k`, `𝔸^{k'} → 𝔸^k` is a pullback
  square of schemes.

## Implementation notes

The setting is that of `PointedCone.IsWeaklySemistable.pushoutMonoid_eq_toricMonoid`: `ℝ` is a
linearly ordered field `𝕜`, `ℂ` an arbitrary commutative ring `k`, the coordinates are finite
types `ι` and `κ`, and the cone `σ` lives in `𝕜 ⊗[ℤ] N` for a lattice `N` paired perfectly with
`M` by `p`. As for `toricMorphism`, the dual map `φ^*` of `φ` is supplied as
`ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M` with the adjointness `p (ψ m') u = m' (φ u)`, and the
hypothesis that `φ_𝕜` maps `σ` into the orthant is the one making `X_φ` defined.

The character lattice of `σ_h` is `Hom(N_h, ℤ) = Module.Dual ℤ N_h` with the evaluation pairing;
this is the identification `M_h ≅ Hom(N_h, ℤ)` of
`exists_linearEquiv_pushoutLattice_dual_pushoutDual`. The dual maps of `π_N`, `φ_h` and
`h^T = Matrix.mulVecLin h` are then their `LinearMap.dualMap`s (precomposed with `p` for `π_N`).

The affine space `𝔸^k` is the affine toric variety of the orthant `𝕜^ι_{≥0}`, cut out by the
coordinate functionals `e_j^* = LinearMap.proj j` as in `ToroidalChart`; it is isomorphic to
`AlgebraicGeometry.AffineSpace` through the coordinates `t_j = χ^{e_j^*}`, and composing the
two maps to `𝔸^k` with this isomorphism does not change the fibre product. The statement that the
induced morphism to the fibre product is an isomorphism, together with the commutativity of the
square that defines that morphism, is `CategoryTheory.IsPullback`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u w

private theorem isPushout_of_ringEquiv_tensor {R A B C : Type w} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] (Ψ : A ⊗[R] B ≃+* C) (a : A →+* C)
    (b : B →+* C) (ha : ∀ x, Ψ (x ⊗ₜ 1) = a x) (hb : ∀ y, Ψ (1 ⊗ₜ y) = b y) :
    IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom a) (CommRingCat.ofHom b) := by
  refine (CommRingCat.isPushout_tensorProduct R A B).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (RingEquiv.toCommRingCatIso Ψ) ?_ ?_ ?_ ?_
  · simp
  · simp
  · ext x; simp [ha]
  · ext y; simp [hb]

private theorem isPushout_transfer {R0 R A B0 B C : Type w} [CommRing R0] [CommRing R]
    [CommRing A] [CommRing B0] [CommRing B] [CommRing C] (f0 : R0 →+* A) (g0 : R0 →+* B0)
    (a : A →+* C) (b0 : B0 →+* C)
    (h0 : IsPushout (CommRingCat.ofHom f0) (CommRingCat.ofHom g0) (CommRingCat.ofHom a)
      (CommRingCat.ofHom b0))
    (θ : R0 ≃+* R) (η : B0 ≃+* B) (f : R →+* A) (g : R →+* B) (b : B →+* C)
    (hf : ∀ x, f0 x = f (θ x)) (hg : ∀ x, η (g0 x) = g (θ x)) (hb : ∀ y, b0 y = b (η y)) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom a)
      (CommRingCat.ofHom b) := by
  refine h0.of_iso θ.toCommRingCatIso (Iso.refl _) η.toCommRingCatIso (Iso.refl _) ?_ ?_ ?_ ?_
  · ext x; simp [hf]
  · ext x; simp [hg]
  · ext x; simp
  · ext y; simp [hb]

private theorem mem_toricMonoid_iff {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {A : Type*} [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R) (σ : Set (A ⊗[R] N)) (m : M) :
    m ∈ toricMonoid A p σ ↔ ∀ u ∈ σ, 0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ m) := Iff.rfl

/-- The orthant `𝕜^κ_{≥0}`. -/
private abbrev orthant (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (κ : Type*) [Fintype κ] : Set (𝕜 ⊗[ℤ] (κ → ℤ)) :=
  {u | ∀ l : κ, 0 ≤ pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj l)}

private theorem mem_orthantMonoid_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ] (m : Module.Dual ℤ (κ → ℤ)) :
    m ∈ toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
      (orthant 𝕜 κ) ↔ ∀ l, 0 ≤ m (Pi.single l 1) := by
  rw [mem_toricMonoid_iff]
  refine ⟨fun H l => ?_, fun H u hu => ?_⟩
  · simpa using H (1 ⊗ₜ Pi.single l 1) fun l' => by
      by_cases h : l' = l <;> simp [Pi.single_apply, h]
  · have hm : m = ∑ l, (m (Pi.single l 1)) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
      apply (Pi.basisFun ℤ κ).ext
      intro i
      simp [Pi.single_apply]
    rw [hm, tmul_sum, map_sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul]
    exact zsmul_nonneg (hu l) (H l)

private theorem of'_mem_supportedSubalgebra {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

/-- The monomial map `c ↦ ∑ c_l e_l^*`. -/
private noncomputable def orthantGen (κ : Type*) [Fintype κ] :
    (κ →₀ ℕ) →+ Module.Dual ℤ (κ → ℤ) :=
  AddMonoidHom.mk' (fun c => ∑ l, ((c l : ℕ) : ℤ) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)))
    (fun c c' => by simp [add_smul, Finset.sum_add_distrib])

private theorem orthantGen_apply (κ : Type*) [Fintype κ] [DecidableEq κ] (c : κ →₀ ℕ) (l : κ) :
    orthantGen κ c (Pi.single l 1) = (c l : ℤ) := by
  simp [orthantGen, Pi.single_apply]

private theorem orthantGen_injective (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Function.Injective (orthantGen κ) := by
  intro c c' h
  ext l
  have := congrArg (fun m : Module.Dual ℤ (κ → ℤ) => m (Pi.single l 1)) h
  simp only [orthantGen_apply] at this
  exact_mod_cast this

private theorem orthantGen_surj (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (κ : Type*) [Fintype κ] [DecidableEq κ] (m : Module.Dual ℤ (κ → ℤ))
    (hm : m ∈ toricMonoid 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ)) :
    ∃ c, orthantGen κ c = m := by
  rw [mem_orthantMonoid_iff] at hm
  refine ⟨Finsupp.equivFunOnFinite.symm fun l => (m (Pi.single l 1)).toNat, ?_⟩
  apply (Pi.basisFun ℤ κ).ext
  intro i
  simp only [Pi.basisFun_apply]
  rw [orthantGen_apply]
  simp [Int.toNat_of_nonneg (hm i)]

private theorem proj_mem_orthantMonoid (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ] (l : κ) :
    (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) ∈ toricMonoid 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ) := by
  rw [mem_orthantMonoid_iff]
  intro l'
  by_cases h : l = l' <;> simp [Pi.single_apply, h]

/-- `k[t_l] → k[P_{𝕜^κ_{≥0}}]`, `t_l ↦ χ^{e_l^*}`. -/
private noncomputable def orthantAlgHom (k : Type*) [CommRing k] (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ] :
    MvPolynomial κ k →ₐ[k] supportedSubalgebra k (toricMonoid 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ)) :=
  MvPolynomial.aeval fun l =>
    ⟨AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)),
      of'_mem_supportedSubalgebra _ (proj_mem_orthantMonoid 𝕜 κ l)⟩

private theorem orthantAlgHom_X (k : Type*) [CommRing k] (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ] (l : κ) :
    (orthantAlgHom k 𝕜 κ (MvPolynomial.X l) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
  simp [orthantAlgHom]

private theorem orthantAlgHom_val (k : Type*) [CommRing k] (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ]
    (x : MvPolynomial κ k) :
    (orthantAlgHom k 𝕜 κ x : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.mapDomain (orthantGen κ) x := by
  let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen κ)
  have := MvPolynomial.algHom_ext (f := (Subalgebra.val _).comp (orthantAlgHom k 𝕜 κ)) (g := g)
    (fun l => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, orthantAlgHom_X]
      show _ = AddMonoidAlgebra.mapDomain (orthantGen κ) (AddMonoidAlgebra.single _ _)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply]
      congr 1
      have : orthantGen κ (Finsupp.single l 1) = LinearMap.proj l := by
        apply (Pi.basisFun ℤ κ).ext
        intro i
        simp only [Pi.basisFun_apply]
        rw [orthantGen_apply]
        by_cases h : l = i <;> simp [Pi.single_apply, h, Finsupp.single_apply]
      exact this.symm)
  exact AlgHom.congr_fun this x

private theorem orthantAlgHom_bijective (k : Type*) [CommRing k] (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Function.Bijective (orthantAlgHom k 𝕜 κ) := by
  classical
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have := congrArg Subtype.val hxy
    rw [orthantAlgHom_val, orthantAlgHom_val] at this
    exact AddMonoidAlgebra.mapDomain_injective (orthantGen_injective κ) this
  · rintro ⟨y, hy⟩
    have hy' : y ∈ AddMonoidAlgebra.supported k k
        ((toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthant 𝕜 κ) : AddSubmonoid _) : Set _) := hy
    let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
      AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen κ)
    have hle : AddMonoidAlgebra.supported k k
        ((toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthant 𝕜 κ) : AddSubmonoid _) : Set _) ≤ LinearMap.range g.toLinearMap := by
      rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, rfl⟩ := orthantGen_surj 𝕜 κ t ht
      refine ⟨AddMonoidAlgebra.single c 1, ?_⟩
      show AddMonoidAlgebra.mapDomain (orthantGen κ) (AddMonoidAlgebra.single c 1) = _
      rw [AddMonoidAlgebra.mapDomain_single]
    obtain ⟨x, hx⟩ := hle hy'
    refine ⟨x, Subtype.ext ?_⟩
    rw [orthantAlgHom_val]
    exact hx

/-- `k[t_l] ≃ k[P_{𝕜^κ_{≥0}}]`, `t_l ↦ χ^{e_l^*}`. -/
private noncomputable def orthantAlgEquiv (k : Type*) [CommRing k] (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (κ : Type*) [Fintype κ] [DecidableEq κ] :
    MvPolynomial κ k ≃ₐ[k] supportedSubalgebra k (toricMonoid 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ)) :=
  AlgEquiv.ofBijective (orthantAlgHom k 𝕜 κ) (orthantAlgHom_bijective k 𝕜 κ)

/-- A toric morphism is `Spec` of a `k`-algebra map acting on characters by `χ^{m'} ↦ χ^{ψ m'}`. -/
private theorem exists_toricMorphism_eq_spec {R N N' : Type*} {M M' : Type u} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N'] [Module R N'] (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    ∃ g : supportedSubalgebra k (toricMonoid A p' σ') →ₐ[k] supportedSubalgebra k (toricMonoid A p σ),
      (∀ x, (g x : AddMonoidAlgebra k M) =
        AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom (x : AddMonoidAlgebra k M')) ∧
      toricMorphism k A φ ψ hφψ hσ = Spec.map (CommRingCat.ofHom g.toRingHom) :=
  ⟨_, fun _ => rfl, rfl⟩

/-- Two `k`-algebra maps out of `k[P]` agree if they agree on the characters of `P`. -/
private theorem algHom_ext_supported {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {C : Type*} [Semiring C] [Algebra k C]
    (f g : supportedSubalgebra k P →ₐ[k] C)
    (h : ∀ (q : M) (hq : q ∈ P), f ⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra P hq⟩ =
      g ⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra P hq⟩) : f = g := by
  have toSupp : ∀ x : AddMonoidAlgebra k M,
      x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) →
        x ∈ supportedSubalgebra k P := fun x hx => by
    have : x ∈ AddMonoidAlgebra.supported k k (P : Set M) := by
      rw [AddMonoidAlgebra.supported_eq_span_single]; exact hx
    exact this
  have key : ∀ (x : AddMonoidAlgebra k M)
      (hxs : x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M))),
      f ⟨x, toSupp x hxs⟩ = g ⟨x, toSupp x hxs⟩ := by
    intro x hxs
    induction hxs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact h q hq
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add x y hx hy ihx ihy =>
      have := congrArg₂ (· + ·) ihx ihy
      simpa [← map_add] using this
    | smul a x hx ih =>
      have := congrArg (a • ·) ih
      simpa [← map_smul] using this
  ext ⟨x, hx⟩
  have hxs : x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) := by
    rw [← AddMonoidAlgebra.supported_eq_span_single]; exact hx
  exact key x hxs

private theorem mapDomain_mem_supported' {k : Type*} [CommSemiring k] {M M' : Type*} [AddMonoid M]
    [AddMonoid M'] (f : M →+ M') (S : Set M) (T : Set M') (hf : ∀ m ∈ S, f m ∈ T)
    {x : AddMonoidAlgebra k M} (hx : x ∈ AddMonoidAlgebra.supported k k S) :
    AddMonoidAlgebra.mapDomain f x ∈ AddMonoidAlgebra.supported k k T := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hx ⊢
  intro t ht
  rw [AddMonoidAlgebra.coeff_mapDomain] at ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 ht))
  exact hf m (hx hm)

/-- An isomorphism `e : M ≃+ M'` carrying the submonoid `S` onto `S'` induces
`k[S] ≃ₐ[k] k[S']`. -/
private noncomputable def transportSupported (k : Type*) [CommRing k] {M M' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] (e : M ≃+ M') (S : AddSubmonoid M) (S' : AddSubmonoid M')
    (hS : ∀ m, m ∈ S ↔ e m ∈ S') :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.mapDomainAlgHom k k e.toAddMonoidHom).comp
      (supportedSubalgebra k S).val).codRestrict (supportedSubalgebra k S') (fun x =>
        mapDomain_mem_supported' e.toAddMonoidHom (S : Set M) (S' : Set M')
          (fun m hm => (hS m).1 hm) x.2))
    ⟨fun x y hxy => Subtype.ext (AddMonoidAlgebra.mapDomain_injective e.injective
        (congrArg Subtype.val hxy)), fun y => by
      refine ⟨⟨AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom (y : AddMonoidAlgebra k M'),
        mapDomain_mem_supported' e.symm.toAddMonoidHom (S' : Set M') (S : Set M)
          (fun m' hm' => (hS _).2 (by simpa using hm')) y.2⟩, Subtype.ext ?_⟩
      show AddMonoidAlgebra.mapDomain e.toAddMonoidHom
        (AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom _) = _
      apply AddMonoidAlgebra.ext
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain,
        ← Finsupp.mapDomain_comp]
      have : (⇑e.toAddMonoidHom ∘ ⇑e.symm.toAddMonoidHom) = id := by ext; simp
      rw [this, Finsupp.mapDomain_id]⟩

private theorem prod_X_pow_eq_monomial' {k κ : Type*} [CommSemiring k] [Fintype κ] (n : κ → ℕ) :
    ∏ l, MvPolynomial.X (R := k) l ^ n l =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
  simp

private theorem mem_toricMonoid_comp {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M N' : Type*} [AddCommGroup M] [AddCommGroup N']
    (e : M ≃ₗ[ℤ] Module.Dual ℤ N') (σ : Set (𝕜 ⊗[ℤ] N')) (m : M) :
    m ∈ toricMonoid 𝕜 e.toLinearMap σ ↔
      e m ∈ toricMonoid 𝕜 (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N') σ := by
  rw [mem_toricMonoid_iff, mem_toricMonoid_iff]
  refine forall₂_congr fun u _ => ?_
  have : ∀ u : 𝕜 ⊗[ℤ] N', pairingBaseChange 𝕜 (e.toLinearMap).flip u (1 ⊗ₜ m) =
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N').flip u
        (1 ⊗ₜ e m) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [this]

private theorem orthantGen_toNat {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (h : Matrix ι κ ℤ) (hh : ∀ j l, 0 ≤ h j l) (j : ι) :
    orthantGen κ (Finsupp.equivFunOnFinite.symm fun l => (h j l).toNat) =
      h.mulVecLin.dualMap (LinearMap.proj j) := by
  apply (Pi.basisFun ℤ κ).ext
  intro i
  simp only [Pi.basisFun_apply]
  rw [orthantGen_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Int.toNat_of_nonneg (hh j i)]

private theorem surjective_of_isWeaklySemistable {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) : Function.Surjective φ := by
  have hv : ∀ j : ι, ∃ v : N, φ v = Pi.single j 1 := by
    intro j
    obtain ⟨ρ, v, h1, h2, h3, c, hc, h4⟩ := hws.1.2 j
    obtain ⟨j', h5⟩ := hws.2 ρ h1 v h2 h3
    refine ⟨v, ?_⟩
    have hj : j' = j := by
      by_contra hne
      have := congrFun (h4.symm.trans h5) j
      simp [Pi.single_apply, Ne.symm hne] at this
      omega
    subst hj
    exact h5
  intro a
  choose v hv using hv
  refine ⟨∑ j, a j • v j, ?_⟩
  ext i
  simp [map_sum, hv, Finset.sum_apply, Pi.single_apply]

private theorem mapsTo_orthant_mulVecLin (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (h : Matrix ι κ ℤ) (hh : ∀ j l, 0 ≤ h j l) :
    Set.MapsTo (h.mulVecLin.baseChange 𝕜) (orthant 𝕜 κ) (orthant 𝕜 ι) := by
  intro u hu j
  have key : ∀ v : 𝕜 ⊗[ℤ] (κ → ℤ),
      pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
        (h.mulVecLin.baseChange 𝕜 v) (1 ⊗ₜ LinearMap.proj j) =
      ∑ l, (h j l : 𝕜) * pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip v
        (1 ⊗ₜ LinearMap.proj l) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm,
        mul_left_comm]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  rw [key]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (Int.cast_nonneg (hh j l)) (hu l)

/-- The square of rings underlying the four toric morphisms is a pushout. -/
private theorem isPushout_toric_core
    {k : Type*} [CommRing k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M N ι κ : Type u} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = m' (φ u))
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l)
    (e : pushoutLattice p φ h ≃ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
    (he : ∀ m c' x, e (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l)
    (T : supportedSubalgebra k (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
        (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h))))
    (hT : ∀ x, (T x : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) =
      AddMonoidAlgebra.mapDomain e.toAddEquiv.toAddMonoidHom
        (x : AddMonoidAlgebra k (pushoutLattice p φ h)))
    (gπ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) →ₐ[k]
      supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
        (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h))))
    (hgπ : ∀ x, (gπ x : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) =
      AddMonoidAlgebra.mapDomain
        ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap ∘ₗ p).toAddMonoidHom
        (x : AddMonoidAlgebra k M))
    (gφ : supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ)) →ₐ[k]
      supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
        (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h))))
    (hgφ : ∀ x, (gφ x : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) =
      AddMonoidAlgebra.mapDomain
        (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap.toAddMonoidHom
        (x : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))))
    (gf : supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)) (orthant 𝕜 ι)) →ₐ[k]
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hgf : ∀ x, (gf x : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom
        (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))))
    (gt : supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)) (orthant 𝕜 ι)) →ₐ[k]
      supportedSubalgebra k (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthant 𝕜 κ)))
    (hgt : ∀ x, (gt x : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.mapDomain h.mulVecLin.dualMap.toAddMonoidHom
        (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ)))) :
    IsPushout (CommRingCat.ofHom gf.toRingHom) (CommRingCat.ofHom gt.toRingHom)
      (CommRingCat.ofHom gπ.toRingHom) (CommRingCat.ofHom gφ.toRingHom) := by
  classical
  let θι := orthantAlgEquiv k 𝕜 ι
  let θκ := orthantAlgEquiv k 𝕜 κ
  let f : MvPolynomial ι k →ₐ[k] supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    gf.comp θι.toAlgHom
  have hμ : ∀ j v, p (ψ (LinearMap.proj j)) v = φ v j := fun j v => by rw [hφψ]; rfl
  have hf : ∀ j, (f (MvPolynomial.X j) : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.of' k M (ψ (LinearMap.proj j)) := by
    intro j
    show (gf (orthantAlgHom k 𝕜 ι (MvPolynomial.X j)) : AddMonoidAlgebra k M) = _
    rw [hgf, orthantAlgHom_X, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  obtain ⟨Φ, hΦ⟩ := hws.exists_algEquiv_tensorProduct_pushoutMonoid hσ hσs
    (fun j => ψ (LinearMap.proj j)) hμ f hf hh
  letI : Algebra (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := f.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial ι k) (MvPolynomial κ k) :=
    (MvPolynomial.aeval fun j =>
      ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k)
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have ha : ∀ x, (Φ.trans T) (x ⊗ₜ 1) = gπ x := by
    have : ((Φ.trans T).toAlgHom.comp Algebra.TensorProduct.includeLeft :
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) →ₐ[k] _) = gπ := by
      apply algHom_ext_supported
      intro q hq
      apply Subtype.ext
      have h1 := hΦ ⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra _ hq⟩ q 0 rfl
      have key : e (Submodule.Quotient.mk (q, fun l => (((0 : κ →₀ ℕ) l : ℕ) : ℤ))) =
          ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap ∘ₗ p) q := by
        ext x
        rw [he]
        simp
      show ((T (Φ (⟨AddMonoidAlgebra.of' k M q, of'_mem_supportedSubalgebra _ hq⟩ ⊗ₜ 1))) :
        AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) = _
      rw [hT, show (1 : MvPolynomial κ k) = MvPolynomial.monomial 0 1 from rfl, h1, hgπ]
      simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k)) key
    intro x
    exact AlgHom.congr_fun this x
  have hb : ∀ y : MvPolynomial κ k, (Φ.trans T) (1 ⊗ₜ y) = gφ (θκ y) := by
    have : ((Φ.trans T).toRingEquiv.toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom : MvPolynomial κ k →+* _) =
        (gφ.comp θκ.toAlgHom).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (algebraMap (MvPolynomial ι k) (MvPolynomial κ k)) (MvPolynomial.C r) =
            MvPolynomial.C r := by
          show MvPolynomial.aeval (fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat)
            (MvPolynomial.C r) = _
          rw [MvPolynomial.aeval_C]; rfl
        have e2 : (algebraMap (MvPolynomial ι k)
            (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))
            (MvPolynomial.C r) = algebraMap k _ r := f.commutes r
        have L : (Φ.trans T) (1 ⊗ₜ MvPolynomial.C r) = algebraMap k _ r := by
          rw [← e1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, ha, e2]
          exact gπ.commutes r
        have R : gφ (θκ (MvPolynomial.C r)) = algebraMap k _ r := by
          rw [← MvPolynomial.algebraMap_eq]
          exact (gφ.comp θκ.toAlgHom).commutes r
        exact L.trans R.symm
      · intro l
        apply Subtype.ext
        have h1 := hΦ 1 0 (Finsupp.single l 1) (by
          simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def])
        have key : e (Submodule.Quotient.mk (0, fun l' => (((Finsupp.single l 1 : κ →₀ ℕ) l' : ℕ) : ℤ))) =
            (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap
              (LinearMap.proj l) := by
          ext x
          rw [he]
          simp [Finsupp.single_apply]
        have hθ : ((θκ (MvPolynomial.X l) : supportedSubalgebra k (toricMonoid 𝕜
            (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
            (orthant 𝕜 κ))) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
            AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) :=
          orthantAlgHom_X k 𝕜 κ l
        show ((T (Φ ((1 : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) ⊗ₜ
          MvPolynomial.X l))) : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) =
          ((gφ (θκ (MvPolynomial.X l)) : _) : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h)))
        rw [hT, hgφ, hθ, show (MvPolynomial.X l : MvPolynomial κ k) =
          MvPolynomial.monomial (Finsupp.single l 1) 1 from rfl, h1]
        simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
        exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k)) key
    intro y
    exact RingHom.congr_fun this y
  have hg' : ∀ x : MvPolynomial ι k,
      θκ (algebraMap (MvPolynomial ι k) (MvPolynomial κ k) x) = gt (θι x) := by
    have : (θκ.toAlgHom.comp (MvPolynomial.aeval fun j =>
        ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat) : MvPolynomial ι k →ₐ[k] _) =
        gt.comp θι.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      apply Subtype.ext
      have hθ : ((θι (MvPolynomial.X j) : supportedSubalgebra k (toricMonoid 𝕜
          (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ))
          (orthant 𝕜 ι))) : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))) =
          AddMonoidAlgebra.of' k _ (LinearMap.proj j : Module.Dual ℤ (ι → ℤ)) :=
        orthantAlgHom_X k 𝕜 ι j
      have hθκ : ∀ x : MvPolynomial κ k, ((θκ x : supportedSubalgebra k (toricMonoid 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthant 𝕜 κ))) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
          AddMonoidAlgebra.mapDomain (orthantGen κ) x := fun x => orthantAlgHom_val k 𝕜 κ x
      show ((θκ (MvPolynomial.aeval (fun j => ∏ l, MvPolynomial.X (R := k) l ^ (h j l).toNat)
          (MvPolynomial.X j)) : supportedSubalgebra k (toricMonoid 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthant 𝕜 κ))) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
          ((gt (θι (MvPolynomial.X j)) : _) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)))
      rw [hgt, hθ, MvPolynomial.aeval_X, prod_X_pow_eq_monomial', hθκ]
      have hmd : AddMonoidAlgebra.mapDomain (orthantGen κ)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun l => (h j l).toNat) (1 : k)) =
          AddMonoidAlgebra.single (orthantGen κ
            (Finsupp.equivFunOnFinite.symm fun l => (h j l).toNat)) (1 : k) :=
        AddMonoidAlgebra.mapDomain_single
      rw [hmd, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k))
        (orthantGen_toNat h hh j)
    intro x
    exact AlgHom.congr_fun this x
  exact isPushout_transfer (algebraMap (MvPolynomial ι k) _) (algebraMap (MvPolynomial ι k) _)
    gπ.toRingHom (gφ.comp θκ.toAlgHom).toRingHom
    (isPushout_of_ringEquiv_tensor (Φ.trans T).toRingEquiv gπ.toRingHom
      (gφ.comp θκ.toAlgHom).toRingHom ha hb)
    θι.toRingEquiv θκ.toRingEquiv gf.toRingHom gt.toRingHom gφ.toRingHom (fun x => rfl) hg'
    (fun y => rfl)

/-- Let `σ ⊆ 𝕜 ⊗[ℤ] N` and `φ : N →ₗ[ℤ] (ι → ℤ)` satisfy `PointedCone.IsWeaklySemistable`, with `σ`
salient and rational polyhedral, mapped by `φ_𝕜` into the orthant `𝕜^ι_{≥0}`, with `ψ` the dual map
of `φ`, and let `h : Matrix ι κ ℤ` have nonnegative entries. Let `N_h` be the pushout dual, with
projections `π_N`, `φ_h`, and `σ_h = pushoutCone σ φ h`, a cone in `𝕜 ⊗[ℤ] N_h` whose character
lattice is `Module.Dual ℤ N_h`. Then the square of toric morphisms `X_{π_N} : X_{σ_h} ⟶ X_σ`,
`X_{φ_h} : X_{σ_h} ⟶ 𝔸^κ`, `X_φ : X_σ ⟶ 𝔸^ι` and `X_{h^T} : 𝔸^κ ⟶ 𝔸^ι` is a pullback square, where
`𝔸^ι` is the affine toric variety of the orthant `𝕜^ι_{≥0}`: the morphism
`(X_{π_N}, X_{φ_h}) : X_{σ_h} ⟶ X_σ ×_{𝔸^ι} 𝔸^κ` is an isomorphism. -/
@[mmp "lem_tsr_ws_toric_base_change"]
public theorem PointedCone.IsWeaklySemistable.isPullback_toricMorphism_pushoutCone
    {k : Type*} [CommRing k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M N ι κ : Type u} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = m' (φ u))
    (hφσ : Set.MapsTo (φ.baseChange 𝕜) (σ : Set (𝕜 ⊗[ℤ] N))
      {u | ∀ j : ι, 0 ≤ pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l) :
    IsPullback
      (toricMorphism k 𝕜
        (p := (LinearMap.id :
          Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))) (p' := p)
        (LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype)
        ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap ∘ₗ p)
        (fun _ _ => rfl) (σ := (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)))
        (σ' := (σ : Set (𝕜 ⊗[ℤ] N))) (fun _ hu => hu.1))
      (toricMorphism k 𝕜
        (p := (LinearMap.id :
          Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h)))
        (p' := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
        (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype)
        (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap
        (fun _ _ => rfl) (σ := (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)))
        (σ' := {u | ∀ l : κ, 0 ≤ pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u
          (1 ⊗ₜ LinearMap.proj l)})
        (fun _ hu l => hu.2 ⟨l, rfl⟩))
      (toricMorphism k 𝕜 (p := p) (p' := LinearMap.id) φ ψ hφψ hφσ)
      (toricMorphism k 𝕜
        (p := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
        (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
        h.mulVecLin h.mulVecLin.dualMap (fun _ _ => rfl)
        (σ := {u | ∀ l : κ, 0 ≤ pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u
          (1 ⊗ₜ LinearMap.proj l)})
        (σ' := {u | ∀ j : ι, 0 ≤ pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
          (1 ⊗ₜ LinearMap.proj j)})
        (by
          intro u hu j
          have key : ∀ v : 𝕜 ⊗[ℤ] (κ → ℤ),
              pairingBaseChange 𝕜
                (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
                (h.mulVecLin.baseChange 𝕜 v) (1 ⊗ₜ LinearMap.proj j) =
              ∑ l, (h j l : 𝕜) * pairingBaseChange 𝕜
                (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip v
                (1 ⊗ₜ LinearMap.proj l) := by
            intro v
            induction v using TensorProduct.induction_on with
            | zero => simp
            | tmul a c =>
              simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm,
                mul_left_comm]
            | add x y hx hy =>
              simp only [map_add, LinearMap.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
          rw [key]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (Int.cast_nonneg (hh j l)) (hu l))) := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_pushoutLattice_dual_pushoutDual (p := p)
    (surjective_of_isWeaklySemistable hws) h
  have hP : ∀ m, m ∈ pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h ↔
      e.toAddEquiv m ∈ toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
        (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)) := by
    intro m
    rw [hws.pushoutMonoid_eq_toricMonoid hσ hσs hh e.toLinearMap he, mem_toricMonoid_comp]
    rfl
  let T := transportSupported k e.toAddEquiv (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h)
    (toricMonoid 𝕜
        (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
        (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h))) hP
  have hT : ∀ x, (T x : AddMonoidAlgebra k (Module.Dual ℤ (pushoutDual φ h))) =
      AddMonoidAlgebra.mapDomain e.toAddEquiv.toAddMonoidHom
        (x : AddMonoidAlgebra k (pushoutLattice p φ h)) := fun x => rfl
  obtain ⟨gπ, hgπ, hmπ⟩ := exists_toricMorphism_eq_spec k 𝕜
    (p := (LinearMap.id :
          Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))) (p' := p)
    (LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype)
    ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap ∘ₗ p)
    (fun _ _ => rfl) (σ := (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)))
    (σ' := (σ : Set (𝕜 ⊗[ℤ] N))) (fun _ hu => hu.1)
  obtain ⟨gφ, hgφ, hmφ⟩ := exists_toricMorphism_eq_spec k 𝕜
    (p := (LinearMap.id :
          Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h)))
    (p' := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
    (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype)
    (LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap
    (fun _ _ => rfl) (σ := (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)))
    (σ' := orthant 𝕜 κ) (fun _ hu l => hu.2 ⟨l, rfl⟩)
  obtain ⟨gf, hgf, hmf⟩ := exists_toricMorphism_eq_spec k 𝕜 (p := p)
    (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ))) φ ψ hφψ hφσ
  obtain ⟨gt, hgt, hmt⟩ := exists_toricMorphism_eq_spec k 𝕜
    (p := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
    (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
    h.mulVecLin h.mulVecLin.dualMap (fun _ _ => rfl)
    (σ := orthant 𝕜 κ) (σ' := orthant 𝕜 ι) (mapsTo_orthant_mulVecLin 𝕜 h hh)
  rw [hmπ, hmφ, hmf, hmt]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_toric_core hws hσ hσs hφψ hh e he T hT gπ hgπ gφ hgφ gf hgf gt hgt)

end MMP

end
