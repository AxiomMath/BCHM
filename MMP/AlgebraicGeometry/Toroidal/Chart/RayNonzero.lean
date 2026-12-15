module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponent
public import MMP.AlgebraicGeometry.Toroidal.Chart.GenericPointToricDivisor

/-!
# No ray of a face chart maps to zero

Let `f : X → B` be a morphism and `D_X` a divisor on `X` with `Supp D_X ⊆ f⁻¹(Supp D_B)`, and let a
toroidal chart of `f` with respect to `(D_X, D_B)` at a point `x` be given, with cone
`(τ, φ : N → ℤ^k)` and data `(W, p, w, c)`, such that the image `pr_{X_τ}(c(w))` of the base point
lies on the closed orbit `V(𝔪_τ)` of `X_τ`. Then `φ(v_ρ) ≠ 0` for every ray `ρ ∈ τ(1)`.

Write `h_τ = pr_{X_τ} ∘ c` and `ψ = φ^*(e_1^* + ⋯ + e_k^*)`. The chart conditions give
`h_τ⁻¹(∂X_τ) = (pr_X ∘ p)⁻¹(Supp D_X) ⊆ h_τ⁻¹(V(χ^ψ))`. The generic point of the toric divisor
`D_ρ ⊆ ∂X_τ` lies in the image of `h_τ`, so `χ^ψ` lies in the orbit ideal `𝔭_{τ,ρ}`, which forces
`⟨ψ, v_ρ⟩ > 0`, hence `φ(v_ρ) ≠ 0`.

## Main results

* `ToroidalChart.apply_ne_zero_of_isRayOf`: no ray of the cone of a toroidal chart whose base point
  lies on the closed orbit is mapped to zero by `φ`.

## Implementation notes

* `pr_{X_τ}` is the first projection `pullback.fst` of the fibre product, and `V(𝔪_τ)` is
  `PrimeSpectrum.zeroLocus` of `orbitIdeal k ℝ _ τ τ`. The rays of `τ` are taken with respect to
  the evaluation pairing of `Module.Dual ℤ N` (`PointedCone.IsRayOf`), as for the toric boundary in
  `ToroidalChart`.
* The conclusion is stated for every `v ∈ N` with `ρ = ℝ_{≥0} (1 ⊗ v)`. The primitive generator
  `v_ρ` is such an element, and every other one is a positive multiple of it, so this is the same
  assertion.
* Abramovich and Karu [AK00] assume `Supp D_X = f⁻¹(Supp D_B)`; only the inclusion `⊆` is used.
* The standing assumptions of [AK00] — `(B, D_B)` an snc pair, `X` a normal variety, `D_X` reduced
  and `x` a closed point — are not needed and are omitted. The base field is an arbitrary field `k`
  in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- A monomial of `k[P_σ]` lying in the orbit ideal `𝔭_{σ,F}` of a subset `F ⊆ σ` is nonzero
on some point of `F`. -/
private theorem exists_ne_zero_of_single_mem_orbitIdeal {k : Type*} [Field k] {M N : Type*}
    [AddCommMonoid M] [Module ℤ M] [AddCommMonoid N] [Module ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {σ F : Set (ℝ ⊗[ℤ] N)} (hF : F ⊆ σ) (x : supportedSubalgebra k (toricMonoid ℝ p σ)) (m : M)
    (hx : (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1)
    (hmem : x ∈ orbitIdeal k ℝ p σ F) :
    ∃ u ∈ F, pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  let Q : Set M := {m | ∃ u ∈ F, pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) ≠ 0}
  have hP : ∀ a ∈ toricMonoid ℝ p σ, ∀ u ∈ σ, 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ[ℤ] a) :=
    fun _ ha => ha
  have hQ : ∀ a ∈ Q, ∀ b ∈ toricMonoid ℝ p σ, a ∈ toricMonoid ℝ p σ → a + b ∈ Q := by
    rintro a ⟨u, hu, ha⟩ b hb haP
    refine ⟨u, hu, ?_⟩
    rw [TensorProduct.tmul_add, map_add]
    exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hP a haP u (hF hu)) (Ne.symm ha))
      (hP b hb u (hF hu))).ne'
  let J : Ideal (supportedSubalgebra k (toricMonoid ℝ p σ)) :=
    { carrier := {a | ∀ m ∈ (a : AddMonoidAlgebra k M).coeff.support, m ∈ Q}
      zero_mem' := by intro m hm; simp at hm
      add_mem' := by
        intro a b ha hb m hm
        have : m ∈ (a : AddMonoidAlgebra k M).coeff.support ∪
            (b : AddMonoidAlgebra k M).coeff.support := by
          simpa using Finsupp.support_add hm
        rcases Finset.mem_union.1 this with h | h
        · exact ha m h
        · exact hb m h
      smul_mem' := by
        intro c a ha m hm
        have hm' : m ∈ ((c : AddMonoidAlgebra k M) * (a : AddMonoidAlgebra k M)).coeff.support :=
          hm
        obtain ⟨i, hi, j, hj, rfl⟩ :=
          Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hm')
        have hiP : i ∈ toricMonoid ℝ p σ := AddMonoidAlgebra.mem_supported.1 c.2 hi
        have hjP : j ∈ toricMonoid ℝ p σ := AddMonoidAlgebra.mem_supported.1 a.2 hj
        rw [add_comm]
        exact hQ j (ha j hj) i hiP hjP }
  have hle : orbitIdeal k ℝ p σ F ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro a ⟨m', ⟨hm'P, hm'Q⟩, ha⟩ m'' hm''
    rw [← ha, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single] at hm''
    have := Finsupp.support_single_subset hm''
    simp only [Finset.mem_singleton] at this
    subst this
    exact hm'Q
  obtain ⟨u, hu, h⟩ := hle hmem m (by rw [hx]; simp [AddMonoidAlgebra.coeff_single])
  exact h (hne u hu)

/-- The pullback of the monomial `t₁ ⋯ t_n` along the toric morphism `X_σ → 𝔸^n` induced by `φ`
is the character `χ^ψ`, with `ψ = φ^*(e₁* + ⋯ + e_n*)`. -/
private theorem exists_appTop_prod_coord_eq_single {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] {n : ℕ}
    (σ : Set (ℝ ⊗[ℤ] N)) (σ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (φ : N →ₗ[ℤ] (Fin n → ℤ)) (hφ : Set.MapsTo (φ.baseChange ℝ) σ σ')
    (e : ULift.{u} (Fin n) → supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)) σ'))
    (he : ∀ j, (e j : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) =
      AddMonoidAlgebra.single (LinearMap.proj j.down) 1) :
    ∃ χ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ),
      (χ : AddMonoidAlgebra k (Module.Dual ℤ N)) =
        AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1 ∧
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl)
          hφ ≫
        AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j => (Scheme.ΓSpecIso _).inv (e j))).appTop
        (∏ j, AffineSpace.coord (Spec (.of k)) j) = (Scheme.ΓSpecIso _).inv χ := by
  have key : ∀ (R : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)) σ') →+*
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ))
      (hR : ∀ a, (R a : AddMonoidAlgebra k (Module.Dual ℤ N)) =
        AddMonoidAlgebra.mapDomainAlgHom k k φ.dualMap.toAddMonoidHom
          (a : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ)))),
      ∃ χ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ),
      (χ : AddMonoidAlgebra k (Module.Dual ℤ N)) =
        AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1 ∧
      (Spec.map (CommRingCat.ofHom R) ≫
        AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j => (Scheme.ΓSpecIso _).inv (e j))).appTop
        (∏ j, AffineSpace.coord (Spec (.of k)) j) = (Scheme.ΓSpecIso _).inv χ := by
    intro R hR
    refine ⟨∏ j, R (e j), ?_, ?_⟩
    · have h1 : ((∏ j, R (e j) : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)) :
            AddMonoidAlgebra k (Module.Dual ℤ N)) =
          ∏ j, (R (e j) : AddMonoidAlgebra k (Module.Dual ℤ N)) :=
        map_prod (Subalgebra.val _) _ _
      rw [h1]
      simp only [hR, he, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      rw [AddMonoidAlgebra.prod_single]
      simp only [Finset.prod_const_one]
      congr 1
      simp only [boundaryMonomialExponent, map_sum]
      exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
    · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      simp only [map_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [AffineSpace.homOfVector_appTop_coord]
      exact (congrArg (fun F => F.hom (e j))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom R))).symm
  exact key _ (fun a => rfl)

/-- If a point of a fibre product `X ×_Y V` lies in `V(g^* T)` through the second projection, then
it lies in `V(h^* T)` through the first. -/
private theorem notMem_basicOpen_fst {X V Y W : Scheme.{u}} (h : X ⟶ Y) (g : V ⟶ Y)
    (c : W ⟶ pullback h g) (T : Γ(Y, ⊤)) (ζ : W) (y : X) (s : Γ(X, ⊤))
    (hy : (c ≫ pullback.fst h g).base ζ = y) (hs : h.appTop T = s)
    (hζ : (c ≫ pullback.snd h g).base ζ ∉ V.basicOpen (g.appTop T)) :
    y ∉ X.basicOpen s := by
  subst hy hs
  intro hmem
  apply hζ
  have e : h.base ((c ≫ pullback.fst h g).base ζ) = g.base ((c ≫ pullback.snd h g).base ζ) :=
    congrArg (fun t => t.base ζ) (c ≫= pullback.condition (f := h) (g := g))
  have h1 : (c ≫ pullback.fst h g).base ζ ∈ h ⁻¹ᵁ Y.basicOpen T := by
    rwa [Scheme.preimage_basicOpen]
  have h2 : (c ≫ pullback.snd h g).base ζ ∈ g ⁻¹ᵁ Y.basicOpen T := by
    change g.base _ ∈ Y.basicOpen T
    rw [← e]
    exact h1
  rwa [Scheme.preimage_basicOpen] at h2

/-- The dual `Module.Dual ℤ N` of an abelian group is additively torsion-free. -/
public theorem isAddTorsionFree_dual {N : Type*} [AddCommGroup N] :
    IsAddTorsionFree (Module.Dual ℤ N) := by
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- Pairing the boundary monomial exponent `ψ = φ^*(e₁* + ⋯ + e_n*)` with a multiple of a vector
`v` killed by `φ` gives zero. -/
public theorem pairingBaseChange_smul_tmul_boundaryMonomialExponent {N : Type*} [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) (v : N) (t : ℝ) (h0 : φ v = 0) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
      (t • ((1 : ℝ) ⊗ₜ[ℤ] v : ℝ ⊗[ℤ] N)) ((1 : ℝ) ⊗ₜ[ℤ] boundaryMonomialExponent φ) = 0 := by
  have hp : ∀ ψ' : Module.Dual ℤ N, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip ((1 : ℝ) ⊗ₜ[ℤ] v)
      ((1 : ℝ) ⊗ₜ[ℤ] ψ') = ((ψ' v : ℤ) : ℝ) := by
    intro ψ'
    simp
  have hψ : boundaryMonomialExponent φ v = 0 := by
    simp [boundaryMonomialExponent, h0]
  rw [map_smul, LinearMap.smul_apply, hp, hψ]
  simp

/-- **No ray of a face chart maps to zero.** Let `c` be a toroidal chart of `f : X ⟶ B` with
respect to `(D_X, D_B)` at `x`, with cone `(c.σ, c.φ)`, where `Supp D_X ⊆ f⁻¹(Supp D_B)`, such
that `pr_{X_σ}(c.c(c.w))` lies in `V(𝔪_σ)`. Then for every ray `ρ` of `c.σ` and every `v ∈ c.N`
generating `ρ`, in particular the primitive generator `v_ρ`, one has `c.φ v ≠ 0`. -/
@[mmp "lem_tsr_wsc_ray_nonzero"]
public theorem ToroidalChart.apply_ne_zero_of_isRayOf {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    (hsupp : (DX.supp : Set X) ⊆ f.base ⁻¹' (DB.supp : Set B))
    {x : X} (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
      ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
        PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
        ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
        c.φ v ≠ 0 := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  intro hw ρ v hρ hρv
  obtain ⟨η, ⟨ζ, hζ⟩, hgen⟩ := c.exists_isGenericPoint_toricDivisor_mem_range hw ρ hρ
  have hF : (ρ : Set (ℝ ⊗[ℤ] c.N)) ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI := isAddTorsionFree_dual (N := c.N)
  have hprime := isPrime_orbitIdeal k ℝ
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hF
  obtain ⟨χ, hχ, hχT⟩ := exists_appTop_prod_coord_eq_single c.σ _ c.φ c.mapsTo
    (fun j => ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) (1 : k), by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      rw [AddMonoidAlgebra.coeff_single]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact fun _ hu => hu j.down⟩) (fun _ => rfl)
  have hηD : η ∈ ((toricDivisor k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) (ρ : Set (ℝ ⊗[ℤ] c.N))).support : Set _) :=
    hgen.def ▸ subset_closure (Set.mem_singleton η)
  have hηB : η ∈ ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.σ).support : Set _) := by
    show η ∈ closure _
    exact subset_closure (Set.mem_iUnion₂.2 ⟨ρ, hρ, hηD⟩)
  have hζB : ζ ∈ (c.c ≫ pullback.fst _ _).base ⁻¹'
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.σ).support : Set _) := by
    rw [Set.mem_preimage, hζ]
    exact hηB
  rw [← c.preimage_supp] at hζB
  have h1 : f.base ((c.p ≫ pullback.fst f c.q).base ζ) ∈ (DB.supp : Set B) := hsupp hζB
  have h2 : f.base ((c.p ≫ pullback.fst f c.q).base ζ) =
      c.q.base ((c.p ≫ pullback.snd f c.q).base ζ) :=
    congrArg (fun t => t.base ζ) (c.p ≫= pullback.condition (f := f) (g := c.q))
  have h3 : (c.p ≫ pullback.snd f c.q).base ζ ∈ c.V.zeroLocus {∏ j, c.z j} := by
    rwa [← c.isSNCChart.preimage_supp, Set.mem_preimage, ← h2]
  rw [Scheme.mem_zeroLocus_iff] at h3
  have h4 := h3 _ (Set.mem_singleton _)
  have hg : (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down).appTop
      (∏ j, AffineSpace.coord (Spec (.of k)) j) = ∏ j, c.z j := by
    rw [map_prod]
    simp only [AffineSpace.homOfVector_appTop_coord]
    exact Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)
  have h5 := notMem_basicOpen_fst _ _ c.c (∏ j, AffineSpace.coord (Spec (.of k)) j) ζ η _
    hζ hχT (by
    rw [hg, c.c_snd]
    exact h4)
  rw [basicOpen_eq_of_affine] at h5
  have h6 : χ ∈ η.asIdeal := by
    by_contra hχ
    exact h5 ((PrimeSpectrum.mem_basicOpen _ _).2 hχ)
  have hspec : η ⤳ (⟨orbitIdeal k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))
      (ρ : Set (ℝ ⊗[ℤ] c.N)), hprime⟩ :
      PrimeSpectrum (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))))) :=
    hgen.specializes ((PrimeSpectrum.mem_zeroLocus _ _).2 (fun a ha => ha))
  have h7 : χ ∈ orbitIdeal k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))
      (ρ : Set (ℝ ⊗[ℤ] c.N)) :=
    (PrimeSpectrum.le_iff_specializes _ _).2 hspec h6
  obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_single_mem_orbitIdeal
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hF χ _ hχ h7
  intro h0
  rw [hρv] at hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
  apply hne
  have ht : t • ((1 : ℝ) ⊗ₜ[ℤ] v : ℝ ⊗[ℤ] c.N) = (t : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] v) := rfl
  rw [ht]
  exact pairingBaseChange_smul_tmul_boundaryMonomialExponent c.φ v t h0

end MMP
