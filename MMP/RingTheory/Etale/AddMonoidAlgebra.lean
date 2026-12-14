module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Fiber

/-!
# Group algebras of finite-index extensions are finite étale

Let `j : A →+ B` be a homomorphism of abelian groups and `k` a commutative ring. If `j` is
injective with finite cokernel and some `d : ℕ` invertible in `k` kills `B ⧸ j(A)`, then the
induced map of group algebras `k[A] → k[B]` is finite and étale. Indeed `k[B]` is a free
`k[A]`-module with basis the characters of a set of coset representatives of `B ⧸ j(A)`, and it
is formally unramified: for `b ∈ B` the character `χ^b` satisfies `(χ^b)^d = χ^{d b} ∈ k[A]`, so
`d (χ^b)^{d-1} dχ^b = 0` and hence `dχ^b = 0`.

The prototypical example is the dual `ψ^* : Hom(N'', ℤ) → Hom(N₂, ℤ)` of an injective map of
lattices `ψ : N₂ → N''` of finite index `d`: it is injective, its image has finite index and `d`
kills its cokernel, so the corresponding map of tori is finite étale when `d` is invertible.

## Main results

* `AddMonoidAlgebra.nonempty_linearEquiv_mapDomain`: for an injective `j`, `k[B]` is a free
  `k[A]`-module with basis indexed by `B ⧸ j(A)`.
* `AddMonoidAlgebra.finite_and_etale_mapDomain`: `k[A] → k[B]` is finite and étale.
* `LinearMap.injective_dualMap_of_index_ne_zero`, `LinearMap.index_nsmul_mem_range_dualMap`,
  `LinearMap.finite_quotient_range_dualMap`: the dual of a finite-index embedding of lattices.
* `RingHom.RespectsIso.of_ringEquiv_comm`: an isomorphism-invariant property of ring
  homomorphisms is transported along a commutative square of ring isomorphisms.
-/

@[expose] public section

namespace AddMonoidAlgebra

variable {k : Type*} [CommRing k] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- If `d` is a unit of `k` and `d • b ∈ j(A)` for every `b : B`, then the group algebra `k[B]`
is formally unramified over `k[A]`. -/
private theorem formallyUnramified_mapDomain (j : A →+ B) (d : ℕ) (hd : IsUnit (d : k))
    (hdB : ∀ b, d • b ∈ j.range) :
    letI := (mapDomainAlgHom k k j :
      AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.toAlgebra
    Algebra.FormallyUnramified (AddMonoidAlgebra k A) (AddMonoidAlgebra k B) := by
  letI := (mapDomainAlgHom k k j :
    AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.toAlgebra
  haveI : IsScalarTower k (AddMonoidAlgebra k A) (AddMonoidAlgebra k B) :=
    IsScalarTower.of_algebraMap_eq fun r => by simp [RingHom.algebraMap_toAlgebra]
  set D := KaehlerDifferential.D (AddMonoidAlgebra k A) (AddMonoidAlgebra k B)
  have hmon : ∀ b : B, D (single b 1) = 0 := by
    intro b
    obtain ⟨a, ha⟩ := hdB b
    have hx : IsUnit (single b (1 : k)) :=
      IsUnit.of_mul_eq_one (single (-b) 1) (by simp [single_mul_single, one_def])
    have hdS : IsUnit (d : AddMonoidAlgebra k B) := by
      simpa using hd.map (algebraMap k (AddMonoidAlgebra k B))
    have h := D.leibniz_pow (single b (1 : k)) d
    rw [show single b (1 : k) ^ d = algebraMap _ _ (single a (1 : k)) by
        simp [RingHom.algebraMap_toAlgebra, mapDomain_single, ha, single_pow],
      Derivation.map_algebraMap, ← Nat.cast_smul_eq_nsmul (AddMonoidAlgebra k B), ← mul_smul]
      at h
    exact (hdS.mul (hx.pow _)).smul_eq_zero.1 h.symm
  have hall : ∀ s, D s = 0 := by
    intro s
    induction s using AddMonoidAlgebra.induction_on with
    | of m => simpa [AddMonoidAlgebra.of_apply] using hmon m
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x hx =>
      rw [Algebra.smul_def, Derivation.leibniz,
        IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k A) (AddMonoidAlgebra k B),
        Derivation.map_algebraMap, hx]
      simp
  refine ⟨(Submodule.subsingleton_iff (AddMonoidAlgebra k B)).1
    (subsingleton_iff_bot_eq_top.1 ?_)⟩
  rw [← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨s, rfl⟩
  exact hall s

/-- For an injective `j : A →+ B`, the group algebra `k[B]` is a free `k[A]`-module with basis
indexed by `B ⧸ j(A)`, given by the characters of a choice of coset representatives. -/
theorem nonempty_linearEquiv_mapDomain (j : A →+ B) (hj : Function.Injective j) :
    letI := (mapDomainAlgHom k k j :
      AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.toAlgebra
    Nonempty (((B ⧸ j.range) →₀ AddMonoidAlgebra k A) ≃ₗ[AddMonoidAlgebra k A]
      AddMonoidAlgebra k B) := by
  letI := (mapDomainAlgHom k k j :
    AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.toAlgebra
  classical
  let s : (B ⧸ j.range) → B := fun q => Quotient.out q
  have hs : ∀ q : B ⧸ j.range, ((s q : B) : B ⧸ j.range) = q :=
    fun q => QuotientAddGroup.out_eq' q
  have hdec : ∀ b : B, ∃ a, j a = b - s (b : B ⧸ j.range) := fun b => by
    rw [← AddMonoidHom.mem_range, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs,
      sub_self]
  choose proj hproj using hdec
  let T : ((B ⧸ j.range) →₀ AddMonoidAlgebra k A) →ₗ[AddMonoidAlgebra k A]
      AddMonoidAlgebra k B :=
    Finsupp.linearCombination (AddMonoidAlgebra k A) (fun q => single (s q) (1 : k))
  have hT : ∀ (q : B ⧸ j.range) (a : A) (c : k),
      T (Finsupp.single q (single a c)) = single (j a + s q) c := by
    intro q a c
    simp only [T, Finsupp.linearCombination_single, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra]
    simp [mapDomain_single, single_mul_single]
  let ρ : AddMonoidAlgebra k B →+ ((B ⧸ j.range) →₀ AddMonoidAlgebra k A) :=
    (Finsupp.liftAddHom (fun b : B => (Finsupp.singleAddHom (b : B ⧸ j.range)).comp
      (singleAddHom (proj b)))).comp
        (coeffAddEquiv : AddMonoidAlgebra k B ≃+ (B →₀ k)).toAddMonoidHom
  have hρ : ∀ (b : B) (c : k), ρ (single b c) =
      Finsupp.single (b : B ⧸ j.range) (single (proj b) c) := by
    intro b c
    simp [ρ, coeff_single]
  have hTρ : ∀ x, T (ρ x) = x := by
    intro x
    have : T.toAddMonoidHom.comp ρ = AddMonoidHom.id _ := by
      refine AddMonoidAlgebra.addHom_ext' fun b => AddMonoidHom.ext fun c => ?_
      change T (ρ (single b c)) = single b c
      rw [hρ, hT, hproj]
      simp
    exact DFunLike.congr_fun this x
  have hkey : ∀ (q : B ⧸ j.range) (a : A),
      ((j a + s q : B) : B ⧸ j.range) = q ∧ proj (j a + s q) = a := by
    intro q a
    have h1 : ((j a + s q : B) : B ⧸ j.range) = q := by
      rw [QuotientAddGroup.mk_add, hs,
        (QuotientAddGroup.eq_zero_iff (j a)).2 (AddMonoidHom.mem_range.2 ⟨a, rfl⟩), zero_add]
    refine ⟨h1, hj ?_⟩
    rw [hproj, h1]
    simp
  have hρT : ∀ y, ρ (T y) = y := by
    intro y
    have : ρ.comp T.toAddMonoidHom = AddMonoidHom.id _ := by
      refine Finsupp.addHom_ext fun q r => ?_
      change ρ (T (Finsupp.single q r)) = Finsupp.single q r
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, hx, hy]
      | single a c => rw [hT, hρ, (hkey q a).1, (hkey q a).2]
    exact DFunLike.congr_fun this y
  exact ⟨LinearEquiv.ofBijective T ⟨Function.LeftInverse.injective hρT,
    Function.RightInverse.surjective hTρ⟩⟩

/-- Let `j : A →+ B` be a homomorphism of abelian groups and `d` a unit of `k` with
`d • b ∈ j(A)` for every `b : B`. If `j` is injective with finite cokernel (or if `k` is the zero
ring), then the map of group algebras `k[A] → k[B]` is finite and étale. -/
theorem finite_and_etale_mapDomain (j : A →+ B) (d : ℕ) (hd : IsUnit (d : k))
    (hdB : ∀ b, d • b ∈ j.range)
    (h : (Function.Injective j ∧ Finite (B ⧸ j.range)) ∨ Subsingleton k) :
    (mapDomainAlgHom k k j : AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.Finite ∧
      (mapDomainAlgHom k k j :
        AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.Etale := by
  letI := (mapDomainAlgHom k k j :
    AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k B).toRingHom.toAlgebra
  haveI := formallyUnramified_mapDomain j d hd hdB
  obtain ⟨_, hfin⟩ : Module.Free (AddMonoidAlgebra k A) (AddMonoidAlgebra k B) ∧
      Module.Finite (AddMonoidAlgebra k A) (AddMonoidAlgebra k B) := by
    rcases h with ⟨hj, _⟩ | _
    · obtain ⟨T⟩ := nonempty_linearEquiv_mapDomain (k := k) j hj
      exact ⟨Module.Free.of_equiv T, Module.Finite.equiv T⟩
    · haveI : Subsingleton (AddMonoidAlgebra k B) := coeff_injective.subsingleton
      exact ⟨Module.Free.of_basis (Module.Basis.empty (ι := Empty) _),
        Module.Finite.of_basis (Module.Basis.empty (ι := Empty) _)⟩
  haveI : Module.FinitePresentation (AddMonoidAlgebra k A) (AddMonoidAlgebra k B) :=
    Module.finitePresentation_of_projective _ _
  exact ⟨hfin, Algebra.Etale.of_formallyUnramified_of_flat⟩

end AddMonoidAlgebra

namespace LinearMap

variable {N₂ N'' : Type*} [AddCommGroup N₂] [AddCommGroup N''] (ψ : N₂ →ₗ[ℤ] N'')

/-- For an injective `ψ : N₂ →ₗ[ℤ] N''` whose range has index `d`, multiplication by `d` factors
through `ψ` on both sides: there is `φ : N'' →ₗ[ℤ] N₂` with `ψ ∘ φ = d` and `φ ∘ ψ = d`. -/
private theorem exists_index_nsmul_inverse (hψ : Function.Injective ψ) :
    ∃ φ : N'' →ₗ[ℤ] N₂, (∀ n, ψ (φ n) = (range ψ).toAddSubgroup.index • n) ∧
      ∀ x, φ (ψ x) = (range ψ).toAddSubgroup.index • x := by
  have hmem : ∀ n : N'', ∃ m, ψ m = (range ψ).toAddSubgroup.index • n :=
    AddSubgroup.nsmul_index_mem (range ψ).toAddSubgroup
  choose φ hφ using hmem
  refine ⟨(AddMonoidHom.mk' φ fun n n' => hψ ?_).toIntLinearMap, hφ, fun x => hψ ?_⟩
  · rw [map_add, hφ, hφ, hφ, smul_add]
  · simp [hφ]

/-- The dual of an injective map of abelian groups whose range has finite index is injective. -/
theorem injective_dualMap_of_index_ne_zero (hψ : Function.Injective ψ)
    (hd : (range ψ).toAddSubgroup.index ≠ 0) : Function.Injective ψ.dualMap := by
  obtain ⟨φ, hψφ, -⟩ := exists_index_nsmul_inverse ψ hψ
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have h := congr($hf (φ n))
  simpa [dualMap_apply, hψφ, hd] using h

/-- If `ψ : N₂ →ₗ[ℤ] N''` is injective and its range has index `d`, then `d` times every linear
form on `N₂` lies in the range of the dual map `ψ^*`. -/
theorem index_nsmul_mem_range_dualMap (hψ : Function.Injective ψ) (b : Module.Dual ℤ N₂) :
    (range ψ).toAddSubgroup.index • b ∈ ψ.dualMap.toAddMonoidHom.range := by
  obtain ⟨φ, -, hφψ⟩ := exists_index_nsmul_inverse ψ hψ
  exact ⟨b.comp φ, by ext x; simp [dualMap_apply, hφψ]⟩

/-- If `ψ : N₂ →ₗ[ℤ] N''` is an injective map with range of finite index out of a lattice, then
the range of the dual map `ψ^*` has finite index in the dual lattice of `N₂`. -/
theorem finite_quotient_range_dualMap [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    (hψ : Function.Injective ψ) (hd : (range ψ).toAddSubgroup.index ≠ 0) :
    Finite (Module.Dual ℤ N₂ ⧸ ψ.dualMap.toAddMonoidHom.range) := by
  haveI : Module.Finite ℤ (Module.Dual ℤ N₂ ⧸ ψ.dualMap.toAddMonoidHom.range) :=
    Module.Finite.of_surjective
      (QuotientAddGroup.mk' ψ.dualMap.toAddMonoidHom.range).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hd)⟩, ?_⟩
  change ((range ψ).toAddSubgroup.index : ℤ) •
    (b : Module.Dual ℤ N₂ ⧸ ψ.dualMap.toAddMonoidHom.range) = 0
  rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact index_nsmul_mem_range_dualMap ψ hψ b

end LinearMap

universe w

/-- A property of ring homomorphisms that respects isomorphisms is transported along a
commutative square whose vertical maps are ring isomorphisms. -/
theorem RingHom.RespectsIso.of_ringEquiv_comm
    {P : ∀ {R S : Type w} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S R' S' : Type w} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] (e₁ : R ≃+* R') (e₂ : S ≃+* S') (f : R →+* S) (g : R' →+* S')
    (h : ∀ x, e₂ (f x) = g (e₁ x)) (hg : P g) : P f := by
  have hf : e₂.symm.toRingHom.comp (g.comp e₁.toRingHom) = f := by
    ext x
    simp [← h]
  exact hf ▸ hP.1 _ e₂.symm (hP.2 g e₁ hg)

/-! Deprecated aliases of the names under which these results were first stated. -/

@[deprecated AddMonoidAlgebra.nonempty_linearEquiv_mapDomain (since := "2026-11-28")]
alias Helpers_lem_tsr_ak_isogeny_etale.nonempty_linearEquiv_mapDomain :=
  AddMonoidAlgebra.nonempty_linearEquiv_mapDomain

@[deprecated AddMonoidAlgebra.finite_and_etale_mapDomain (since := "2026-11-28")]
alias Helpers_lem_tsr_ak_isogeny_etale.finite_and_etale_mapDomain :=
  AddMonoidAlgebra.finite_and_etale_mapDomain

end
