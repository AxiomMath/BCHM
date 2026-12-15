module
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeDivisorOutsideTorus
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Toric.Divisor.LocalRing
public import MMP.AlgebraicGeometry.Toric.LogFormBasisChange
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationSingle

/-!
# Orders of the logarithmic volume form on an affine toric variety

Let `N` be a lattice with dual lattice `M` and real vector space `N_ℝ = ℝ ⊗ N`, and let `σ ⊆ N_ℝ`
be a strictly convex rational polyhedral cone. Write `k[M]` for the group algebra of `M` over a
field `k`, with characters `χ^m`, and `k[P_σ] ⊆ k[M]` for the semigroup algebra of the monoid `P_σ`
of lattice points `m ∈ M` that are nonnegative on `σ`, so that the affine toric variety is
`X_σ = Spec k[P_σ]`; for a ray `ρ` of `σ` let `D_ρ` be its toric divisor. Let `m₁, …, mₙ` be a
basis of `M`. The function field of `X_σ` is the fraction field `k(M)` of `k[M]`, so the
logarithmic form `θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` is a rational top form on `X_σ`. Its
order along a prime divisor `Γ` of `X_σ` is `-1` if `Γ = D_ρ` for a ray `ρ` of `σ`, and `0`
otherwise. Indeed, `θ = (χ^{m₁} ⋯ χ^{mₙ})⁻¹ dχ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}`. On the open torus
`T = Spec k[M] ⊆ X_σ` the characters `χ^{mᵢ}` are units and `dχ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}` generates the
top forms, so `θ` has order `0` along every prime divisor meeting `T`; the prime divisors not
meeting `T` are the `D_ρ`. Along `D_ρ`, choose a basis `e₁, …, eₙ` of `N` with `e₁` the primitive
generator of `ρ`, with dual basis `e₁^*, …, eₙ^*` of `M`; in the coordinates `yᵢ = χ^{eᵢ^*}` the
form is `±(y₁ ⋯ yₙ)⁻¹ dy₁ ∧ ⋯ ∧ dyₙ`, and `y₁` has order `1` along `D_ρ`.

## Main results

* `PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm`: for a basis `b` of `M` and the
  function field `K` of `X_σ`, the order of `θ = logForm k K b` along a prime divisor `Γ` of `X_σ`
  is `-1` if the ideal sheaf of `Γ` is that of a toric divisor `D_ρ` of a ray `ρ` of `σ`, and `0`
  otherwise.

## Implementation notes

The statement in [CLS11] is over `ℂ`; here `k` is an arbitrary field and `N_ℝ` is replaced by
`𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`. The lattices are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank. The field `k` and the group `M` live in one
universe, so that `X_σ` is a scheme over `Spec k` in that universe.

The order is `Mori.PrimeDivisor.ordForm` of the rational `1`-canonical form `θ.toPluriForms`, the
function field `K = k(X_σ)` carrying the `k`-algebra structure of the structure morphism
`X_σ → Spec k`, which is `Spec` of `k → k[P_σ]`. The identification of `K` with `k(M)` is recorded
by a ring homomorphism `φ : k[M] → K` restricting on `k[P_σ] ⊆ k[M]` to the map
`k[P_σ] = Γ(X_σ, 𝒪) → K` taking a global section to its germ at the generic point of `X_σ`; `θ` is
formed in `K` through `φ`. Such a `φ` exists and is unique, since `K` is a fraction field of
`k[P_σ]` and `k[M]` is obtained from `k[P_σ]` by inverting characters. Strict convexity is needed
for this: otherwise `P_σ` lies in a proper subgroup of `M`.

Integrality and local Noetherianity of `X_σ`, needed to form orders along prime divisors, are
taken as instance arguments of the main theorem; both hold, `k[P_σ]` being a finitely generated
`k`-algebra and a domain.

A prime divisor `Γ` equals `D_ρ` when their ideal sheaves agree, `D_ρ` being recorded as the ideal
sheaf `toricDivisor k 𝕜 p σ ρ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

open TensorProduct AlgebraicGeometry CategoryTheory

public section

namespace MMP

universe u

/-- A basis of a free module of rank `n` gives a generator of the top exterior power, which is
nonzero. -/
private theorem exteriorPower_basis_top {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Submodule.span R {exteriorPower.ιMulti R n (⇑b)} = ⊤ ∧
      exteriorPower.ιMulti R n (⇑b) ≠ 0 := by
  have hsub : Subsingleton (Fin n ↪o Fin n) := ⟨fun e e' =>
    DFunLike.ext _ _ (fun x => by rw [e.strictMono.eq_id, e'.strictMono.eq_id])⟩
  let s0 : Set.powersetCard (Fin n) n :=
    Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.id (Fin n))
  have hU : Subsingleton (Set.powersetCard (Fin n) n) :=
    (Set.powersetCard.ofFinEmbEquiv (I := Fin n) (n := n)).symm.subsingleton
  have h0 : (b.exteriorPower n) s0 = exteriorPower.ιMulti R n (⇑b) := by
    rw [exteriorPower.basis_apply]
    simp [exteriorPower.ιMulti_family, s0]
  have hrange : Set.range (b.exteriorPower n) = {exteriorPower.ιMulti R n (⇑b)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩
      rw [Subsingleton.elim s s0, h0]
    · rintro rfl
      exact ⟨s0, h0⟩
  refine ⟨?_, ?_⟩
  · rw [← hrange]; exact (b.exteriorPower n).span_eq
  · rw [← h0]; exact (b.exteriorPower n).ne_zero s0

/-- If a ring `R` with fraction field `K` is a localization of a polynomial ring in the
`y₀, …, y_{n-1}`, then `dy₀ ∧ ⋯ ∧ dy_{n-1}` generates the top forms of `R`, and its image in `K`
is nonzero. -/
private theorem exists_top_generator
    {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
    {R : Type*} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
    [IsFractionRing R K] {n : ℕ} (y : Fin n → R)
    (hinj : Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin n) k →ₐ[k] R))
    (hsurj : ∀ z : R, ∃ f t : MvPolynomial (Fin n) k, IsUnit (MvPolynomial.aeval y t) ∧
      z * MvPolynomial.aeval y t = MvPolynomial.aeval y f) :
    ∃ σ : ⋀[R]^n Ω[R⁄k], Submodule.span R {σ} = ⊤ ∧ Mori.topFormsMap k R K n σ ≠ 0 ∧
      Mori.topFormsMap k R K n σ =
        exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (algebraMap R K (y i))) := by
  classical
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  let B := MvPolynomial (Fin n) k
  letI : Algebra B R := (MvPolynomial.aeval y : B →ₐ[k] R).toRingHom.toAlgebra
  haveI : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq' (by
    ext x
    simp [RingHom.algebraMap_toAlgebra])
  let T : Submonoid B := (IsUnit.submonoid R).comap (algebraMap B R)
  haveI : IsLocalization T R :=
    { map_units := fun t => t.2
      surj := fun z => by
        obtain ⟨f, t, ht, h⟩ := hsurj z
        exact ⟨(f, ⟨t, ht⟩), h⟩
      exists_of_eq := fun {f g} h => ⟨1, by
        have : f = g := hinj h
        rw [this]⟩ }
  haveI := KaehlerDifferential.isLocalizedModule_map k B R T
  let bR := (KaehlerDifferential.mvPolynomialBasis k (Fin n)).ofIsLocalizedModule R T
    (KaehlerDifferential.map k k B R)
  have hbR : ∀ i, bR i = KaehlerDifferential.D k R (y i) := by
    intro i
    simp only [bR]
    rw [Module.Basis.ofIsLocalizedModule_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
    congr 1
    exact MvPolynomial.aeval_X (R := k) y i
  let bK := bR.ofIsLocalizedModule K (nonZeroDivisors R) (KaehlerDifferential.map k k R K)
  have hbK : ∀ i, bK i = KaehlerDifferential.D k K (algebraMap R K (y i)) := by
    intro i
    simp only [bK, Module.Basis.ofIsLocalizedModule_apply, hbR, KaehlerDifferential.map_D]
  obtain ⟨hspan, -⟩ := exteriorPower_basis_top bR
  obtain ⟨-, hne⟩ := exteriorPower_basis_top bK
  have hσ : Mori.topFormsMap k R K n (exteriorPower.ιMulti R n (⇑bR)) =
      exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (algebraMap R K (y i))) := by
    rw [Mori.topFormsMap_ιMulti]
    congr 1
    funext i
    simpa only [bK, Module.Basis.ofIsLocalizedModule_apply] using hbK i
  refine ⟨exteriorPower.ιMulti R n (⇑bR), hspan, ?_, hσ⟩
  rw [hσ]
  have : (⇑bK) = fun i => KaehlerDifferential.D k K (algebraMap R K (y i)) := funext hbK
  rw [← this]
  exact hne

/-- If a rational top form is `c` times the image of a generator of the top forms of the local ring
at a prime divisor, its order is the order of `c`. -/
private theorem ordForm_toPluriForms_of_eq_smul {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] (sX : X ⟶ Spec (.of k)) (Γ : Mori.PrimeDivisor X)
    {n : ℕ} (θ : Mori.RationalTopForms sX n) :
    letI := Mori.stalkAlgebra sX Γ.genericPoint
    letI := Mori.functionFieldAlgebra sX
    haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
    ∀ (σ : ⋀[Γ.localRing]^n Ω[Γ.localRing⁄k]) (hσ : Submodule.span Γ.localRing {σ} = ⊤)
      (h0 : Mori.topFormsMap k Γ.localRing X.functionField n σ ≠ 0) (c : X.functionField)
      (hθ : (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k]) =
        c • Mori.topFormsMap k Γ.localRing X.functionField n σ),
      Γ.ordForm (θ.toPluriForms sX) = X.ord c Γ.genericPoint := by
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  letI := Mori.functionFieldAlgebra sX
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  intro σ hσ h0 c hθ
  rw [Mori.PrimeDivisor.ordForm_eq Γ _ hσ h0]
  congr 1
  unfold Mori.formCoeff
  have h1 : θ.toPluriForms sX = c • (Mori.ZTensorPower.basis
      (Mori.topFormsBasis Γ.localRing hσ h0) 1) () := by
    change PiTensorProduct.tprod X.functionField
      (fun _ : Fin 1 => (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = _
    have := Mori.ZTensorPower.basis_ofNat (Mori.topFormsBasis Γ.localRing hσ h0) 1
    refine Eq.trans ?_ (congrArg (c • ·) this).symm
    simp only [Mori.topFormsBasis_apply]
    have h2 := Mori.tprod_const_smul (K := X.functionField) (n := 1) c
      (Mori.topFormsMap k Γ.localRing X.functionField n σ)
    rw [pow_one] at h2
    have h3 : (fun _ : Fin 1 => (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])) =
        fun _ => c • Mori.topFormsMap k Γ.localRing X.functionField n σ := funext fun _ => hθ
    rw [h3]
    exact h2
  rw [h1]
  simp

private theorem map_of'_mul_map_of'_neg {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M]
    {K : Type*} [Semiring K] (φ : AddMonoidAlgebra k M →+* K) (m : M) :
    φ (AddMonoidAlgebra.of' k M m) * φ (AddMonoidAlgebra.of' k M (-m)) = 1 := by
  rw [← map_mul]
  simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    mul_one]
  rw [← AddMonoidAlgebra.one_def, map_one]

/-- The logarithmic form of a family `m` is `(∏ χ^{mᵢ})⁻¹ • dχ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}`. -/
private theorem logForm_eq_inv_prod_smul {M : Type*} [AddCommGroup M] {k K : Type*} [CommRing k]
    [Field K] [Algebra k K] [Algebra (AddMonoidAlgebra k M) K] {n : ℕ} (m : Fin n → M) :
    logForm k K m =
      (∏ i, algebraMap (AddMonoidAlgebra k M) K (AddMonoidAlgebra.of' k M (m i)))⁻¹ •
        exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K
            (algebraMap (AddMonoidAlgebra k M) K (AddMonoidAlgebra.of' k M (m i)))) := by
  unfold logForm
  have h : ∀ i, algebraMap (AddMonoidAlgebra k M) K (AddMonoidAlgebra.of' k M (-m i)) =
      (algebraMap (AddMonoidAlgebra k M) K (AddMonoidAlgebra.of' k M (m i)))⁻¹ := fun i =>
    eq_inv_of_mul_eq_one_right
      (map_of'_mul_map_of'_neg (algebraMap (AddMonoidAlgebra k M) K) (m i))
  simp only [h]
  rw [AlternatingMap.map_smul_univ, Finset.prod_inv_distrib]

private theorem germ_eq_algebraMap {R : Type u} [CommRing R] (x : PrimeSpectrum R) (c : R) :
    (Spec.stalkIso (CommRingCat.of R) x).commRingCatIsoToRingEquiv
      ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) =
      algebraMap R (Localization.AtPrime x.asIdeal) c := by
  have h := ConcreteCategory.congr_hom (Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) x)
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) = c := by
    simp
  rwa [h2] at h

private theorem isUnit_germ_of_notMem {R : Type u} [CommRing R] (x : PrimeSpectrum R) (s : R)
    (hs : s ∉ x.asIdeal) :
    IsUnit ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom s)) := by
  have h := germ_eq_algebraMap x s
  have hu : IsUnit (algebraMap R (Localization.AtPrime x.asIdeal) s) :=
    IsLocalization.map_units (Localization.AtPrime x.asIdeal) (⟨s, hs⟩ : x.asIdeal.primeCompl)
  rw [← h] at hu
  exact (MulEquiv.isUnit_map _).1 hu

private theorem exists_germ_mul_eq {R : Type u} [CommRing R] (x : PrimeSpectrum R)
    (z : (Spec (CommRingCat.of R)).presheaf.stalk x) :
    ∃ a s : R, s ∉ x.asIdeal ∧
      z * (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom s) =
        (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) := by
  let e := (Spec.stalkIso (CommRingCat.of R) x).commRingCatIsoToRingEquiv
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj x.asIdeal.primeCompl (e z)
  refine ⟨a, s, s.2, e.injective ?_⟩
  rw [map_mul, germ_eq_algebraMap, germ_eq_algebraMap]
  exact h

private theorem appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
  exact this.symm

/-- The additive map `ℕⁿ → M` sending `a` to `∑ aᵢ bᵢ`. -/
private noncomputable def expHom {M : Type*} [AddCommGroup M] {n : ℕ} (b : Fin n → M) :
    (Fin n →₀ ℕ) →+ M :=
  Finsupp.liftAddHom (fun i => multiplesHom M (b i))

private theorem expHom_apply {M : Type*} [AddCommGroup M] {n : ℕ} (b : Fin n → M)
    (a : Fin n →₀ ℕ) : expHom b a = ∑ i, a i • b i := by
  simp [expHom, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]

private theorem expHom_injective {M : Type*} [AddCommGroup M] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ M) : Function.Injective (expHom (⇑b)) := by
  intro a a' h
  rw [expHom_apply, expHom_apply] at h
  have h2 : ∑ i, ((a i : ℤ) - a' i) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
    rw [h, sub_self]
  have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h2
  ext i
  have := this i
  omega

/-- The algebra map `k[X₁, …, Xₙ] → k[M]`, `Xᵢ ↦ χ^{bᵢ}`. -/
private noncomputable def charAlg (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] {n : ℕ}
    (b : Fin n → M) : MvPolynomial (Fin n) k →ₐ[k] AddMonoidAlgebra k M :=
  MvPolynomial.aeval (fun i => AddMonoidAlgebra.of' k M (b i))

private theorem charAlg_monomial (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] {n : ℕ}
    (b : Fin n → M) (a : Fin n →₀ ℕ) (c : k) :
    charAlg k b (MvPolynomial.monomial a c) = AddMonoidAlgebra.single (expHom b a) c := by
  classical
  rw [charAlg, MvPolynomial.aeval_monomial]
  have h1 : (a.prod fun i e => (AddMonoidAlgebra.of' k M (b i)) ^ e) =
      AddMonoidAlgebra.single (expHom b a) (1 : k) := by
    rw [Finsupp.prod]
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow, one_pow]
    rw [AddMonoidAlgebra.prod_single]
    simp only [Finset.prod_const_one, expHom_apply]
    congr 1
    exact Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul])
  rw [h1, AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

private theorem coeff_charAlg_expHom (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] {n : ℕ}
    (b : Fin n → M) (hb : Function.Injective (expHom b)) (g : MvPolynomial (Fin n) k)
    (a : Fin n →₀ ℕ) : (charAlg k b g).coeff (expHom b a) = g.coeff a := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  simp only [charAlg_monomial]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single_apply, hb.eq_iff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · intro ha
    simp [MvPolynomial.notMem_support_iff.1 ha]

private theorem support_charAlg_subset (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M]
    {n : ℕ} (b : Fin n → M) (g : MvPolynomial (Fin n) k) :
    ∀ m ∈ (charAlg k b g).coeff.support, ∃ a ∈ g.support, expHom b a = m := by
  classical
  intro m hm
  have h : charAlg k b g = ∑ a ∈ g.support, AddMonoidAlgebra.single (expHom b a) (g.coeff a) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
    simp only [charAlg_monomial]
  rw [h, AddMonoidAlgebra.coeff_sum] at hm
  have := Finsupp.support_finset_sum hm
  simp only [Finset.mem_biUnion] at this
  obtain ⟨a, ha, hma⟩ := this
  refine ⟨a, ha, ?_⟩
  have hm' : m ∈ (Finsupp.single (expHom b a) (g.coeff a)).support := by
    simpa [AddMonoidAlgebra.coeff_single] using hma
  exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hm')).symm

private theorem charAlg_injective (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ M) : Function.Injective (charAlg k (⇑b)) := by
  intro g g' h
  ext a
  rw [← coeff_charAlg_expHom k b (expHom_injective b) g a, h,
    coeff_charAlg_expHom k b (expHom_injective b) g' a]

private theorem exists_charAlg_eq_single_mul (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (f : AddMonoidAlgebra k M) :
    ∃ N : ℕ, ∀ N' ≥ N, ∃ g, charAlg k (⇑b) g =
      AddMonoidAlgebra.single (N' • ∑ i, b i) (1 : k) * f := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun N' _ => ⟨0, by simp⟩⟩
  | add f f' hf hf' =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨N₁, hN₁⟩ := hf'
    refine ⟨max N N₁, fun N' hN' => ?_⟩
    obtain ⟨g, hg⟩ := hN N' (le_trans (le_max_left _ _) hN')
    obtain ⟨g', hg'⟩ := hN₁ N' (le_trans (le_max_right _ _) hN')
    exact ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩
  | single m c =>
    refine ⟨∑ i, (b.repr m i).natAbs, fun N' hN' => ?_⟩
    have hi : ∀ i, (b.repr m i).natAbs ≤ N' := fun i =>
      le_trans (Finset.single_le_sum (f := fun i => (b.repr m i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hN'
    let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (N' + b.repr m i).toNat)
    have ha : ∀ i, a i = (N' + b.repr m i).toNat := fun i => rfl
    refine ⟨MvPolynomial.monomial a c, ?_⟩
    rw [charAlg_monomial, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    rw [expHom_apply]
    have h1 : ∀ i, (a i : ℤ) = N' + b.repr m i := fun i => by
      have := hi i
      rw [ha]
      omega
    have h2 : ∀ i, a i • b i = N' • b i + b.repr m i • b i := fun i => by
      rw [← natCast_zsmul, h1 i, add_smul, natCast_zsmul]
    simp only [h2, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [b.sum_repr m]

private theorem ord_one_aux {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (z : X) :
    X.ord (1 : X.functionField) z = 0 := by
  have := Scheme.ord_mul (X := X) (x := z) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [mul_one] at this
  omega

private theorem ord_prod_aux {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    {ι : Type*} (s : Finset ι) (f : ι → X.functionField) (hf : ∀ i, f i ≠ 0) :
    X.ord (∏ i ∈ s, f i) z = ∑ i ∈ s, X.ord (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_one_aux]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Scheme.ord_mul (hf a) (Finset.prod_ne_zero_iff.2 fun i _ => hf i), ih]

private theorem ord_inv_prod_aux {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    {ι : Type*} [Fintype ι] (f : ι → X.functionField) (hf : ∀ i, f i ≠ 0) :
    X.ord (∏ i, f i)⁻¹ z = -∑ i, X.ord (f i) z := by
  have hp : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hf i
  have := Scheme.ord_mul (X := X) (x := z) hp (inv_ne_zero hp)
  rw [mul_inv_cancel₀ hp, ord_one_aux, ord_prod_aux z _ f hf] at this
  omega

/-- **The order of a logarithmic form along a chart.** Let the local ring `R` at a prime divisor
be a localization of a polynomial ring in elements `yᵢ ↦ φ(χ^{mᵢ})`. Then the order of
`θ_m` is `-∑ ord(yᵢ)`. -/
private theorem ordForm_logForm_of_chart {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (sX : X ⟶ Spec (.of k))
    (φ : AddMonoidAlgebra k M →+* X.functionField) (Γ : Mori.PrimeDivisor X) {n : ℕ}
    (m : Fin n → M) (y : Fin n → Γ.localRing) :
    letI := Mori.stalkAlgebra sX Γ.genericPoint
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    (∀ i, algebraMap Γ.localRing X.functionField (y i) =
      φ (AddMonoidAlgebra.of' k M (m i))) →
    Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin n) k →ₐ[k] Γ.localRing) →
    (∀ z : Γ.localRing, ∃ f t : MvPolynomial (Fin n) k,
      IsUnit (MvPolynomial.aeval y t) ∧ z * MvPolynomial.aeval y t = MvPolynomial.aeval y f) →
    Γ.ordForm (Mori.RationalTopForms.toPluriForms sX (logForm k X.functionField m)) =
      -∑ i, X.ord (algebraMap Γ.localRing X.functionField (y i)) Γ.genericPoint := by
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  intro hy hinj hsurj
  obtain ⟨σ, hσ, h0, hσK⟩ := exists_top_generator (k := k) (K := X.functionField) y hinj hsurj
  have hne : ∀ i, algebraMap Γ.localRing X.functionField (y i) ≠ 0 := by
    intro i
    rw [hy i]
    exact (isUnit_iff_exists_inv.2
      ⟨φ (AddMonoidAlgebra.of' k M (-m i)), map_of'_mul_map_of'_neg φ (m i)⟩).ne_zero
  have hθ : ((logForm k X.functionField m : ⋀[X.functionField]^n Ω[X.functionField⁄k])) =
      (∏ i, algebraMap Γ.localRing X.functionField (y i))⁻¹ •
        Mori.topFormsMap k Γ.localRing X.functionField n σ := by
    rw [logForm_eq_inv_prod_smul, hσK]
    simp only [hy]
    rfl
  rw [ordForm_toPluriForms_of_eq_smul sX Γ _ σ hσ h0 _ hθ]
  exact ord_inv_prod_aux _ _ hne

/-- **The order of a logarithmic form from the local ring.** Let `O ⊆ k(X)` be the image of the
local ring at a prime divisor. If the characters `χ^{bᵢ}` of a basis lie in `O`, and every element
of `O` is `φ(f)/φ(t)` for polynomials `f, t` in the characters with `φ(t)⁻¹ ∈ O`, then
`ord_Γ(θ_b) = -∑ ord_Γ(χ^{bᵢ})`. -/
private theorem ordForm_logForm_of_range {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (sX : X ⟶ Spec (.of k))
    (φ : AddMonoidAlgebra k M →+* X.functionField) (Γ : Mori.PrimeDivisor X) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ M) :
    letI := Mori.stalkAlgebra sX Γ.genericPoint
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
    (∀ c : k, φ (algebraMap k (AddMonoidAlgebra k M) c) = algebraMap k X.functionField c) →
    Function.Injective φ →
    (∀ i, φ (AddMonoidAlgebra.of' k M (b i)) ∈
      Set.range (algebraMap Γ.localRing X.functionField)) →
    (∀ z ∈ Set.range (algebraMap Γ.localRing X.functionField),
      ∃ f t : MvPolynomial (Fin n) k, φ (charAlg k (⇑b) t) ≠ 0 ∧
        (φ (charAlg k (⇑b) t))⁻¹ ∈ Set.range (algebraMap Γ.localRing X.functionField) ∧
        z * φ (charAlg k (⇑b) t) = φ (charAlg k (⇑b) f)) →
    Γ.ordForm (Mori.RationalTopForms.toPluriForms sX (logForm k X.functionField (⇑b))) =
      -∑ i, X.ord (φ (AddMonoidAlgebra.of' k M (b i))) Γ.genericPoint := by
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  intro hφk hφinj hy hsurj
  haveI : IsScalarTower k (AddMonoidAlgebra k M) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => (hφk c).symm)
  have hRK : Function.Injective (algebraMap Γ.localRing X.functionField) :=
    IsFractionRing.injective Γ.localRing X.functionField
  choose y hy' using hy
  have hcomp : ∀ g : MvPolynomial (Fin n) k,
      algebraMap Γ.localRing X.functionField (MvPolynomial.aeval y g) =
        φ (charAlg k (⇑b) g) := by
    intro g
    let φa : AddMonoidAlgebra k M →ₐ[k] X.functionField := IsScalarTower.toAlgHom k _ _
    have : (IsScalarTower.toAlgHom k Γ.localRing X.functionField).comp (MvPolynomial.aeval y) =
        φa.comp (charAlg k (⇑b)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [charAlg, hy' i, φa]
      rfl
    exact congrArg (fun F => F g) this
  have hinj :
      Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin n) k →ₐ[k] Γ.localRing) := by
    intro g g' h
    apply charAlg_injective k b
    apply hφinj
    rw [← hcomp, ← hcomp, h]
  have hsurj' : ∀ z : Γ.localRing, ∃ f t : MvPolynomial (Fin n) k,
      IsUnit (MvPolynomial.aeval y t) ∧ z * MvPolynomial.aeval y t = MvPolynomial.aeval y f := by
    intro z
    obtain ⟨f, t, ht0, hti, hzt⟩ := hsurj _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hti
    refine ⟨f, t, ?_, ?_⟩
    · refine isUnit_iff_exists_inv.2 ⟨w, hRK ?_⟩
      rw [map_mul, hcomp, hw, map_one, mul_inv_cancel₀ ht0]
    · apply hRK
      rw [map_mul, hcomp, hcomp, hzt]
  rw [ordForm_logForm_of_chart sX φ Γ (⇑b) y hy' hinj hsurj']
  simp only [hy']

/-- The image in the function field of the local ring at a prime divisor of `Spec S` consists of
the fractions `φ(a) / φ(s)` with `s` outside the prime of the divisor. -/
private theorem mem_range_stalk_iff {S : Type u} [CommRing S]
    [IsIntegral (Spec (CommRingCat.of S))]
    (Γ : Mori.PrimeDivisor (Spec (CommRingCat.of S)))
    (φ' : S →+* (Spec (CommRingCat.of S)).functionField)
    (hφ : ∀ a : S, φ' a = (Spec (CommRingCat.of S)).presheaf.germ ⊤
      (genericPoint (Spec (CommRingCat.of S))) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a))
    (x : (Spec (CommRingCat.of S)).functionField) :
    x ∈ Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) ↔
      ∃ a s : S, s ∉ (show PrimeSpectrum S from Γ.genericPoint).asIdeal ∧ x * φ' s = φ' a := by
  haveI : Nonempty (⊤ : (Spec (CommRingCat.of S)).Opens) := ⟨⟨Γ.genericPoint, trivial⟩⟩
  have hγ : ∀ c : S, algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField
      ((Spec (CommRingCat.of S)).presheaf.germ ⊤ Γ.genericPoint trivial
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom c)) = φ' c := by
    intro c
    rw [hφ c]
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (CommRingCat.of S))
      (U := ⊤) (x := Γ.genericPoint) trivial _
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, s, hs, h⟩ := exists_germ_mul_eq (show PrimeSpectrum S from Γ.genericPoint) z
    refine ⟨a, s, hs, ?_⟩
    rw [← hγ, ← hγ, ← map_mul, h]
  · rintro ⟨a, s, hs, h⟩
    have hu := isUnit_germ_of_notMem (show PrimeSpectrum S from Γ.genericPoint) s hs
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    refine ⟨(Spec (CommRingCat.of S)).presheaf.germ ⊤ Γ.genericPoint trivial
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) * w, ?_⟩
    have hs0 : φ' s ≠ 0 := by
      rw [← hγ]
      exact (hu.map (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField)).ne_zero
    have hwk : algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField w =
        (φ' s)⁻¹ := by
      rw [← hγ]
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul, hw, map_one]
    rw [map_mul, hγ, hwk, ← h]
    field_simp

/-- The `k`-algebra structure of `k(X)` for `X = Spec S` over `Spec k` is compatible with a ring
homomorphism `φ' : S → k(X)` given by the germ at the generic point. -/
private theorem phi_algebraMap {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S]
    [IsIntegral (Spec (CommRingCat.of S))]
    (φ' : S →+* (Spec (CommRingCat.of S)).functionField)
    (hφ : ∀ a : S, φ' a = (Spec (CommRingCat.of S)).presheaf.germ ⊤
      (genericPoint (Spec (CommRingCat.of S))) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)) (c : k) :
    letI := Mori.functionFieldAlgebra
      (Spec.map (CommRingCat.ofHom (algebraMap k S)) : Spec (CommRingCat.of S) ⟶ Spec (.of k))
    φ' (algebraMap k S c) = algebraMap k (Spec (CommRingCat.of S)).functionField c := by
  letI := Mori.functionFieldAlgebra
      (Spec.map (CommRingCat.ofHom (algebraMap k S)) : Spec (CommRingCat.of S) ⟶ Spec (.of k))
  rw [hφ]
  have h1 : algebraMap k (Spec (CommRingCat.of S)).functionField c =
      (Spec (CommRingCat.of S)).presheaf.germ ⊤ (genericPoint (Spec (CommRingCat.of S))) trivial
        ((Spec.map (CommRingCat.ofHom (algebraMap k S))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := rfl
  rw [h1, appTop_ΓSpecIso_inv]
  rfl

private lemma single_mem_supportedSubalgebra' {M : Type*} [AddCommGroup M] (k : Type*)
    [CommRing k] (P : AddSubmonoid M) (m : M) (hm : m ∈ P) (r : k) :
    AddMonoidAlgebra.single m r ∈ supportedSubalgebra k P := by
  classical
  have key : ((AddMonoidAlgebra.single m r).coeff.support : Set M) ⊆ P := by
    intro x hx
    have := Finsupp.support_single_subset (a := m) (b := r)
    have hx' : x ∈ ({m} : Finset M) := this hx
    simp only [Finset.mem_singleton] at hx'
    subst hx'
    exact hm
  simpa [AddMonoidAlgebra.mem_supported] using key

private lemma exists_single_mul_mem' {M : Type*} [AddCommGroup M] (k : Type*) [CommRing k]
    (P : AddSubmonoid M) (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m) (f : AddMonoidAlgebra k M) :
    ∃ c ∈ P, AddMonoidAlgebra.single c (1 : k) * f ∈ supportedSubalgebra k P := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, P.zero_mem, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨d, hd, hyd⟩ := hy
    refine ⟨c + d, P.add_mem hc hd, ?_⟩
    have h1 : AddMonoidAlgebra.single (c + d) (1 : k) * x =
        AddMonoidAlgebra.single d (1 : k) * (AddMonoidAlgebra.single c (1 : k) * x) := by
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_comm d c, one_mul]
    have h2 : AddMonoidAlgebra.single (c + d) (1 : k) * y =
        AddMonoidAlgebra.single c (1 : k) * (AddMonoidAlgebra.single d (1 : k) * y) := by
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [mul_add, h1, h2]
    exact add_mem
      ((supportedSubalgebra k P).mul_mem (single_mem_supportedSubalgebra' k P d hd 1) hxc)
      ((supportedSubalgebra k P).mul_mem (single_mem_supportedSubalgebra' k P c hc 1) hyd)
  | single m r =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hP m
    refine ⟨b, hb, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg, add_comm, add_assoc,
      neg_add_cancel, add_zero]
    exact single_mem_supportedSubalgebra' k P a ha r

/-- The germ map `S → k(Spec S)` at the generic point is injective. -/
private theorem germ_generic_injective {S : Type u} [CommRing S]
    [IsIntegral (Spec (CommRingCat.of S))] :
    Function.Injective (fun a : S => (Spec (CommRingCat.of S)).presheaf.germ ⊤
      (genericPoint (Spec (CommRingCat.of S))) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)) := by
  haveI : Nonempty (⊤ : (Spec (CommRingCat.of S)).Opens) :=
    ⟨⟨genericPoint (Spec (CommRingCat.of S)), trivial⟩⟩
  have h1 := Scheme.germToFunctionField_injective (Spec (CommRingCat.of S)) ⊤
  have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom :=
    ((Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv.symm).injective
  exact h1.comp h2

/-- The map `k[M] → k(X_σ)` extending the germ map on `k[P_σ]` is injective. -/
private theorem phi_injective {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (P : AddSubmonoid M) (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    [IsIntegral (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    (φ : AddMonoidAlgebra k M →+*
      (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField)
    (hφ : ∀ a : supportedSubalgebra k P, φ (a : AddMonoidAlgebra k M) =
      (Spec (CommRingCat.of (supportedSubalgebra k P))).presheaf.germ ⊤
        (genericPoint (Spec (CommRingCat.of (supportedSubalgebra k P)))) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨c, -, hc⟩ := exists_single_mul_mem' k P hP f
  have h0 : φ (AddMonoidAlgebra.single c (1 : k) * f) = 0 := by rw [map_mul, hf, mul_zero]
  have h1 := hφ ⟨_, hc⟩
  simp only at h1
  rw [h0] at h1
  have h2 := germ_generic_injective (S := supportedSubalgebra k P)
    (a₁ := ⟨_, hc⟩) (a₂ := 0) (by simp only [map_zero]; exact h1.symm)
  have h3 : AddMonoidAlgebra.single c (1 : k) * f = 0 := congrArg Subtype.val h2
  have h4 : AddMonoidAlgebra.single (-c) (1 : k) *
      (AddMonoidAlgebra.single c (1 : k) * f) = f := by
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, one_mul]
  rw [← h4, h3, mul_zero]

/-- `k(X_σ)` is a fraction field of `k[M]`. -/
private theorem phi_isFractionRing {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [IsDomain (AddMonoidAlgebra k M)]
    (P : AddSubmonoid M) (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    [IsIntegral (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    (φ : AddMonoidAlgebra k M →+*
      (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField)
    (hφ : ∀ a : supportedSubalgebra k P, φ (a : AddMonoidAlgebra k M) =
      (Spec (CommRingCat.of (supportedSubalgebra k P))).presheaf.germ ⊤
        (genericPoint (Spec (CommRingCat.of (supportedSubalgebra k P)))) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom a)) :
    letI := φ.toAlgebra
    IsFractionRing (AddMonoidAlgebra k M)
      (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField := by
  letI := φ.toAlgebra
  have hinj := phi_injective P hP φ hφ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have : t ≠ 0 := nonZeroDivisors.ne_zero ht
    exact (map_ne_zero_iff φ hinj |>.2 this).isUnit
  · intro z
    obtain ⟨a, s, hs, h⟩ := exists_germ_mul_eq
      (show PrimeSpectrum (supportedSubalgebra k P) from genericPoint
        (Spec (CommRingCat.of (supportedSubalgebra k P)))) z
    have hs0 : (s : AddMonoidAlgebra k M) ≠ 0 := by
      intro h0
      apply hs
      have : s = 0 := Subtype.ext h0
      rw [this]
      exact Ideal.zero_mem _
    refine ⟨((a : AddMonoidAlgebra k M),
      ⟨(s : AddMonoidAlgebra k M), mem_nonZeroDivisors_of_ne_zero hs0⟩), ?_⟩
    change z * φ s = φ a
    rw [hφ, hφ]
    exact h
  · intro x y h
    have : x = y := hinj h
    exact ⟨1, by rw [this]⟩

/-- If a multiplicative subset `O` of a field contains all characters `φ(χ^m)` and every element
of `O` is `φ(a) / φ(s)` with `φ(s)⁻¹ ∈ O`, then every element of `O` is `φ(f) / φ(t)` for
polynomials `f, t` in the characters of a basis, with `φ(t)⁻¹ ∈ O`. -/
private theorem exists_charAlg_representation_of_chars_mem {k : Type*} [Field k] {M K : Type*}
    [AddCommGroup M] [Field K] (φ : AddMonoidAlgebra k M →+* K) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ M) (O : Set K) (hmulmem : ∀ x y : K, x ∈ O → y ∈ O → x * y ∈ O)
    (hchar : ∀ m : M, φ (AddMonoidAlgebra.of' k M m) ∈ O)
    (hfrac : ∀ z ∈ O, ∃ a s : AddMonoidAlgebra k M, φ s ≠ 0 ∧ (φ s)⁻¹ ∈ O ∧ z * φ s = φ a) :
    ∀ z ∈ O, ∃ f t : MvPolynomial (Fin n) k, φ (charAlg k (⇑b) t) ≠ 0 ∧
      (φ (charAlg k (⇑b) t))⁻¹ ∈ O ∧ z * φ (charAlg k (⇑b) t) = φ (charAlg k (⇑b) f) := by
  intro z hz
  obtain ⟨a, s, hs, hsi, h⟩ := hfrac z hz
  obtain ⟨Na, hNa⟩ := exists_charAlg_eq_single_mul k b a
  obtain ⟨Ns, hNs⟩ := exists_charAlg_eq_single_mul k b s
  obtain ⟨f, hf⟩ := hNa (max Na Ns) (le_max_left _ _)
  obtain ⟨t, ht⟩ := hNs (max Na Ns) (le_max_right _ _)
  set c : M := (max Na Ns) • ∑ i, b i
  have hφt : φ (charAlg k (⇑b) t) = φ (AddMonoidAlgebra.of' k M c) * φ s := by
    rw [ht, AddMonoidAlgebra.of'_apply, map_mul]
  have hφf : φ (charAlg k (⇑b) f) = φ (AddMonoidAlgebra.of' k M c) * φ a := by
    rw [hf, AddMonoidAlgebra.of'_apply, map_mul]
  have hc0 : φ (AddMonoidAlgebra.of' k M c) ≠ 0 := fun h0 => by
    have := map_of'_mul_map_of'_neg φ c
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  refine ⟨f, t, ?_, ?_, ?_⟩
  · rw [hφt]
    exact mul_ne_zero hc0 hs
  · rw [hφt, mul_inv]
    refine hmulmem _ _ ?_ hsi
    have : (φ (AddMonoidAlgebra.of' k M c))⁻¹ = φ (AddMonoidAlgebra.of' k M (-c)) :=
      inv_eq_of_mul_eq_one_right (map_of'_mul_map_of'_neg φ c)
    rw [this]
    exact hchar _
  · rw [hφt, hφf]
    calc z * (φ (AddMonoidAlgebra.of' k M c) * φ s)
        = φ (AddMonoidAlgebra.of' k M c) * (z * φ s) := by ring
      _ = _ := by rw [h]

/-- **Prime divisors meeting the torus.** If no character `χ^u`, `u ∈ P_σ`, lies in the prime of
the divisor `Γ`, then `ord_Γ(θ_b) = 0`. -/
private theorem ordForm_logForm_eq_zero {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (P : AddSubmonoid M) (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    [IsIntegral (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    [IsLocallyNoetherian (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    (φ : AddMonoidAlgebra k M →+*
      (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField)
    (hφ : ∀ a : supportedSubalgebra k P, φ (a : AddMonoidAlgebra k M) =
      (Spec (CommRingCat.of (supportedSubalgebra k P))).presheaf.germ ⊤
        (genericPoint (Spec (CommRingCat.of (supportedSubalgebra k P)))) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    (Γ : Mori.PrimeDivisor (Spec (CommRingCat.of (supportedSubalgebra k P))))
    (hchar : ∀ (u : M) (hu : u ∈ P), (⟨AddMonoidAlgebra.single u (1 : k),
      single_mem_supportedSubalgebra' k P u hu 1⟩ : supportedSubalgebra k P) ∉
        (show PrimeSpectrum (supportedSubalgebra k P) from Γ.genericPoint).asIdeal) :
    letI sX : Spec (CommRingCat.of (supportedSubalgebra k P)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k P)))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Γ.ordForm (Mori.RationalTopForms.toPluriForms sX
      (logForm k (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField (⇑b))) = 0 := by
  letI sX : Spec (CommRingCat.of (supportedSubalgebra k P)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k P)))
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  let S := supportedSubalgebra k P
  let φ' : S →+* (Spec (CommRingCat.of S)).functionField :=
    φ.comp (supportedSubalgebra k P).val.toRingHom
  have hφ' : ∀ a : S, φ' a = (Spec (CommRingCat.of S)).presheaf.germ ⊤
      (genericPoint (Spec (CommRingCat.of S))) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) := hφ
  have hφk : ∀ c : k, φ (algebraMap k (AddMonoidAlgebra k M) c) = algebraMap k _ c :=
    fun c => phi_algebraMap φ' hφ' c
  have hinj : Function.Injective φ := phi_injective P hP φ hφ
  have hO := mem_range_stalk_iff Γ φ' hφ'
  have hmulmem : ∀ x y : (Spec (CommRingCat.of S)).functionField,
      x ∈ Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) →
      y ∈ Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) →
      x * y ∈ Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) := by
    rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, map_mul _ _ _⟩
  have hchar' : ∀ m : M, φ (AddMonoidAlgebra.of' k M m) ∈
      Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) := by
    intro m
    obtain ⟨a, ha, b', hb', hab⟩ := hP m
    refine (hO _).2 ⟨⟨AddMonoidAlgebra.single a (1 : k),
      single_mem_supportedSubalgebra' k P a ha 1⟩,
      ⟨AddMonoidAlgebra.single b' (1 : k), single_mem_supportedSubalgebra' k P b' hb' 1⟩,
      hchar b' hb', ?_⟩
    change φ (AddMonoidAlgebra.of' k M m) * φ (AddMonoidAlgebra.single b' (1 : k)) =
      φ (AddMonoidAlgebra.single a (1 : k))
    rw [← map_mul, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one,
      ← hab, sub_add_cancel]
  have hRK :
      Function.Injective (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) :=
    IsFractionRing.injective Γ.localRing _
  have hφ'inj : Function.Injective φ' := hinj.comp Subtype.val_injective
  have hne : ∀ s : S, s ∉ (show PrimeSpectrum S from Γ.genericPoint).asIdeal → φ' s ≠ 0 := by
    intro s hs h0
    have : s = 0 := hφ'inj (h0.trans (map_zero φ').symm)
    exact hs (this ▸ Ideal.zero_mem _)
  have hunit : ∀ m : M, ∃ r : Γ.localRing, IsUnit r ∧
      algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField r =
        φ (AddMonoidAlgebra.of' k M m) := by
    intro m
    obtain ⟨r, hr⟩ := hchar' m
    obtain ⟨r', hr'⟩ := hchar' (-m)
    refine ⟨r, isUnit_iff_exists_inv.2 ⟨r', hRK ?_⟩, hr⟩
    rw [map_mul, hr, hr', map_one, map_of'_mul_map_of'_neg]
  have key := ordForm_logForm_of_range sX φ Γ b hφk hinj (fun i => hchar' (b i))
    (exists_charAlg_representation_of_chars_mem φ b _ hmulmem hchar' fun z hz => by
      obtain ⟨a, s, hs, h⟩ := (hO z).1 hz
      refine ⟨a, s, hne s hs, (hO _).2 ⟨1, s, hs, ?_⟩, h⟩
      rw [map_one]
      exact inv_mul_cancel₀ (hne s hs))
  rw [key]
  have : ∀ i, (Spec (CommRingCat.of S)).ord (φ (AddMonoidAlgebra.of' k M (b i)))
      Γ.genericPoint = 0 := by
    intro i
    obtain ⟨r, hr, hrk⟩ := hunit (b i)
    rw [← hrk]
    exact Mori.PrimeDivisor.ord_algebraMap_of_isUnit Γ hr
  rw [Finset.sum_eq_zero (fun i _ => this i), neg_zero]

private lemma withTop_add_sub_cancel' (x y : WithTop ℤ) (h : y ≠ ⊤) : x + y - y = x := by
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp h
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_add]
    simp

/-- The monomial valuation of an element of `k[M]` is its `infDegree`. -/
private lemma monomialValuation_algebraMap' {k M N K : Type*} [CommRing k] [IsDomain k]
    [AddCommGroup M] [IsAddTorsionFree M] [AddCommGroup N] [CommRing K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) (f : AddMonoidAlgebra k M) :
    monomialValuation k p u (algebraMap (AddMonoidAlgebra k M) K f) =
      f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) := by
  classical
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap (AddMonoidAlgebra k M) K f)
  set s := IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap (AddMonoidAlgebra k M) K f) with hs
  have hf : s.1 = f * (s.2 : AddMonoidAlgebra k M) := by
    apply IsFractionRing.injective (AddMonoidAlgebra k M) K
    rw [map_mul, ← hspec]
  have hg : (s.2 : AddMonoidAlgebra k M) ≠ 0 := nonZeroDivisors.coe_ne_zero s.2
  have hfin : (s.2 : AddMonoidAlgebra k M).infDegree
      (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ := by
    intro htop
    unfold AddMonoidAlgebra.infDegree at htop
    rw [Finset.inf_eq_top_iff] at htop
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h0 => hg (AddMonoidAlgebra.ext (h0.trans (by simp))))
    exact WithTop.coe_ne_top (htop m hm)
  unfold monomialValuation
  rw [← hs, hf, infDegree_pairing_mul]
  exact withTop_add_sub_cancel' _ _ hfin

/-- Division by the largest power of a variable. -/
private theorem exists_X_pow_mul_of_ne_zero {k σ : Type*} [Field k] (i : σ) :
    ∀ (g : MvPolynomial σ k), g ≠ 0 →
      ∃ (j : ℕ) (g' : MvPolynomial σ k), g = MvPolynomial.X i ^ j * g' ∧
        ∃ a ∈ g'.support, a i = 0 := by
  classical
  intro g
  induction hd : g.totalDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    intro hg
    by_cases hdiv : (MvPolynomial.X i : MvPolynomial σ k) ∣ g
    · obtain ⟨g1, rfl⟩ := hdiv
      have hg1 : g1 ≠ 0 := right_ne_zero_of_mul hg
      have hX : (MvPolynomial.X i : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero i
      have htd : (MvPolynomial.X i * g1).totalDegree = 1 + g1.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain hX hg1, MvPolynomial.totalDegree_X]
      obtain ⟨j, g', hj, ha⟩ := ih g1.totalDegree (by omega) g1 rfl hg1
      exact ⟨j + 1, g', by rw [hj, pow_succ]; ring, ha⟩
    · refine ⟨0, g, by simp, ?_⟩
      by_contra hno
      have hno' : ∀ a ∈ g.support, a i ≠ 0 := fun a ha h0 => hno ⟨a, ha, h0⟩
      apply hdiv
      conv_rhs => rw [g.as_sum]
      refine Finset.dvd_sum fun a ha => ?_
      rw [MvPolynomial.X_dvd_monomial]
      exact Or.inr (hno' a ha)

private theorem p_expHom_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ}
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) (b : Fin n → M) (i0 : Fin n)
    (hb : ∀ i, p (b i) u = if i = i0 then 1 else 0) (a : Fin n →₀ ℕ) :
    p (expHom b a) u = (a i0 : ℤ) := by
  rw [expHom_apply, map_sum, LinearMap.sum_apply]
  simp [hb]

/-- A polynomial in the characters having a monomial free of the variable `i₀` has monomial
valuation `0`. -/
private theorem monomialValuation_charAlg_eq_zero {k : Type*} [Field k] {M N K : Type*}
    [AddCommGroup M] [IsAddTorsionFree M] [AddCommGroup N] [CommRing K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (i0 : Fin n)
    (hb : ∀ i, p (b i) u = if i = i0 then 1 else 0)
    (g : MvPolynomial (Fin n) k) (hg : ∃ a ∈ g.support, a i0 = 0) :
    monomialValuation k p u (algebraMap (AddMonoidAlgebra k M) K (charAlg k (⇑b) g)) = 0 := by
  classical
  rw [monomialValuation_algebraMap']
  unfold AddMonoidAlgebra.infDegree
  apply le_antisymm
  · obtain ⟨a0, ha0, h0⟩ := hg
    have hmem : expHom (⇑b) a0 ∈ (charAlg k (⇑b) g).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_charAlg_expHom k b (expHom_injective b) g a0]
      exact MvPolynomial.mem_support_iff.1 ha0
    refine (Finset.inf_le hmem).trans ?_
    rw [p_expHom_apply p u b i0 hb, h0]
    simp
  · refine Finset.le_inf fun m hm => ?_
    obtain ⟨a, -, rfl⟩ := support_charAlg_subset k (⇑b) g m hm
    rw [p_expHom_apply p u b i0 hb]
    exact_mod_cast Nat.zero_le _

private theorem withTop_one_aux {K : Type*} [Field K] (w : K → WithTop ℤ)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y) : w 1 = 0 := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hne 1 one_ne_zero)
  have h := hmul 1 1
  rw [mul_one, ← ha, ← WithTop.coe_add] at h
  have : a = a + a := WithTop.coe_injective h
  rw [← ha]
  norm_cast
  omega

/-- An element of a subring `j(R)` of a field with value `0` under a valuation whose nonnegative
part is `j(R)` is a unit of `R`. -/
private theorem isUnit_of_val_eq_zero {R K : Type*} [CommRing R] [Field K] (j : R →+* K)
    (hj : Function.Injective j) (w : K → WithTop ℤ) (h0 : w 0 = ⊤)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y)
    (hO : ∀ x, x ∈ Set.range j ↔ 0 ≤ w x) {r : R} (hr : w (j r) = 0) : IsUnit r := by
  have hx : j r ≠ 0 := by
    intro h
    rw [h, h0] at hr
    exact WithTop.top_ne_coe (a := (0 : ℤ)) hr
  have h1 := withTop_one_aux w hne hmul
  have hinv : w (j r)⁻¹ = 0 := by
    have := hmul (j r) (j r)⁻¹
    rw [mul_inv_cancel₀ hx, h1, hr, zero_add] at this
    exact this.symm
  obtain ⟨r', hr'⟩ := (hO _).2 (by rw [hinv])
  refine isUnit_iff_exists_inv.2 ⟨r', hj ?_⟩
  rw [map_mul, hr', mul_inv_cancel₀ hx, map_one]

/-- An element with value `1` under such a valuation is irreducible. -/
private theorem irreducible_of_val_eq_one {R K : Type*} [CommRing R] [Field K] (j : R →+* K)
    (hj : Function.Injective j) (w : K → WithTop ℤ) (h0 : w 0 = ⊤)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y)
    (hO : ∀ x, x ∈ Set.range j ↔ 0 ≤ w x) {r : R} (hr : w (j r) = 1) : Irreducible r := by
  have h1 := withTop_one_aux w hne hmul
  have hx : j r ≠ 0 := by
    intro h
    rw [h, h0] at hr
    exact WithTop.top_ne_coe (a := (1 : ℤ)) hr
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := hu
    have h2 : w (j r) + w (j (u⁻¹ : Rˣ)) = 0 := by
      rw [← hmul, ← map_mul, ← hu', Units.mul_inv, map_one, h1]
    have h3 : 0 ≤ w (j (u⁻¹ : Rˣ)) := (hO _).1 ⟨_, rfl⟩
    rw [hr] at h2
    have hu0 : j (u⁻¹ : Rˣ) ≠ 0 := by
      intro h
      have := congrArg j (Units.mul_inv u)
      rw [map_mul, h, mul_zero, map_one] at this
      exact one_ne_zero this.symm
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (hne (j (u⁻¹ : Rˣ)) hu0)
    rw [← hc] at h2 h3
    norm_cast at h2 h3
    omega
  · have ha : j a ≠ 0 := by
      intro h
      apply hx
      rw [hab, map_mul, h, zero_mul]
    have hb : j b ≠ 0 := by
      intro h
      apply hx
      rw [hab, map_mul, h, mul_zero]
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (hne _ ha)
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (hne _ hb)
    have hc0 : 0 ≤ w (j a) := (hO _).1 ⟨_, rfl⟩
    have hd0 : 0 ≤ w (j b) := (hO _).1 ⟨_, rfl⟩
    have hsum : w (j a) + w (j b) = 1 := by rw [← hmul, ← map_mul, ← hab, hr]
    rw [← hc, ← hd] at hsum
    rw [← hc] at hc0
    rw [← hd] at hd0
    norm_cast at hsum hc0 hd0
    by_cases hc1 : c = 0
    · left
      exact isUnit_of_val_eq_zero j hj w h0 hne hmul hO (by rw [← hc, hc1]; rfl)
    · right
      refine isUnit_of_val_eq_zero j hj w h0 hne hmul hO ?_
      rw [← hd]
      have : d = 0 := by omega
      rw [this]; rfl

/-- The order along a prime divisor of a uniformizer of the local ring is `1`. -/
private theorem ord_algebraMap_of_irreducible {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (Γ : Mori.PrimeDivisor X) {ϖ : Γ.localRing}
    (hϖ : Irreducible ϖ) :
    X.ord (algebraMap Γ.localRing X.functionField ϖ) Γ.genericPoint = 1 := by
  have hz := Γ.coheight_genericPoint
  have hne : algebraMap Γ.localRing X.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ.localRing X.functionField)).2 hϖ.ne_zero
  rw [Scheme.ord_eq_iff hz hne]
  have : Ring.KrullDimLE 1 Γ.localRing := krullDimLE_of_coheight_le hz.le
  haveI := Γ.isDiscreteValuationRing_localRing
  exact Ring.ordFrac_irreducible hϖ

/-- The value of a power of an element of value `c`. -/
private theorem val_pow_aux {K : Type*} [Field K] (w : K → WithTop ℤ) (hone : w 1 = 0)
    (hmul : ∀ x y, w (x * y) = w x + w y) (x : K) (c : ℤ) (hx : w x = c) (i : ℕ) :
    w (x ^ i) = ((i * c : ℤ) : WithTop ℤ) := by
  induction i with
  | zero => simp [hone]
  | succ i ih =>
    rw [pow_succ, hmul, ih, hx, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

/-- A perfect pairing turns a basis of `N` into a basis of `M` dual to it. -/
private theorem exists_basis_apply_eq_ite {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {n : ℕ} (e : Module.Basis (Fin (n + 1)) ℤ N) :
    ∃ b' : Module.Basis (Fin (n + 1)) ℤ M, ∀ i, p (b' i) (e 0) = if i = 0 then 1 else 0 := by
  let eqv : M ≃ₗ[ℤ] Module.Dual ℤ N :=
    LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
  let b' : Module.Basis (Fin (n + 1)) ℤ M := e.dualBasis.map eqv.symm
  refine ⟨b', fun i => ?_⟩
  have h1 : p (b' i) = e.dualBasis i := by
    have : eqv (b' i) = e.dualBasis i := by
      simp [b']
    exact this
  rw [h1, Module.Basis.dualBasis_apply_self]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, Ne.symm hi]

/-- **Elements of the valuation ring.** Let `v` be a valuation on a fraction field `K` of `k[M]`
such that `φ(χ^{bᵢ})` has value `1` for `i = 0` and `0` otherwise. Then every element of `O`, the
set of elements of nonnegative value, is `φ(f) / φ(t)` for polynomials `f, t` in the characters of
`b` with `φ(t)⁻¹ ∈ O`. -/
private theorem exists_charAlg_representation_of_val_nonneg {k : Type*} [Field k]
    {M N K : Type*} [AddCommGroup M] [AddCommGroup N] [IsAddTorsionFree M]
    [IsDomain (AddMonoidAlgebra k M)] [Field K] (φ : AddMonoidAlgebra k M →+* K)
    (hinj : Function.Injective φ) (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (v : N) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℤ M) (hb : ∀ i, p (b i) v = if i = 0 then 1 else 0)
    (O : Set K) :
    letI := φ.toAlgebra
    ∀ [IsFractionRing (AddMonoidAlgebra k M) K],
    (∀ x : K, x ≠ 0 → monomialValuation k p v x ≠ ⊤) →
    (∀ x y : K, monomialValuation k p v (x * y) =
      monomialValuation k p v x + monomialValuation k p v y) →
    (∀ m : M, monomialValuation k p v (φ (AddMonoidAlgebra.of' k M m)) =
      ((p m v : ℤ) : WithTop ℤ)) →
    (∀ x : K, x ∈ O ↔ 0 ≤ monomialValuation k p v x) →
    ∀ z ∈ O, ∃ f t : MvPolynomial (Fin (n + 1)) k, φ (charAlg k (⇑b) t) ≠ 0 ∧
      (φ (charAlg k (⇑b) t))⁻¹ ∈ O ∧ z * φ (charAlg k (⇑b) t) = φ (charAlg k (⇑b) f) := by
  letI := φ.toAlgebra
  intro hFR hne hmul hvm hOO
  have hone := withTop_one_aux _ hne hmul
  have hcharne : ∀ m : M, φ (AddMonoidAlgebra.of' k M m) ≠ 0 := fun m h => by
    have := map_of'_mul_map_of'_neg φ m
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hΦne : ∀ g : MvPolynomial (Fin (n + 1)) k, g ≠ 0 → φ (charAlg k (⇑b) g) ≠ 0 := by
    intro g hg h
    apply hg
    apply charAlg_injective k b
    apply hinj
    rw [h, map_zero, map_zero]
  have hΦX : ∀ i : ℕ, φ (charAlg k (⇑b) (MvPolynomial.X 0 ^ i)) =
      (φ (AddMonoidAlgebra.of' k M (b 0))) ^ i := by
    intro i
    rw [map_pow, map_pow, charAlg, MvPolynomial.aeval_X]
  intro z hz
  have hz0 : 0 ≤ monomialValuation k p v z := (hOO z).1 hz
  obtain ⟨a, s, hs, hzas⟩ := IsFractionRing.div_surjective (AddMonoidAlgebra k M) z
  obtain ⟨Na, hNa⟩ := exists_charAlg_eq_single_mul k b a
  obtain ⟨Ns, hNs⟩ := exists_charAlg_eq_single_mul k b (s : AddMonoidAlgebra k M)
  obtain ⟨f0, hf0⟩ := hNa (max Na Ns) (le_max_left _ _)
  obtain ⟨g0, hg0⟩ := hNs (max Na Ns) (le_max_right _ _)
  set c : M := (max Na Ns) • ∑ i, b i
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hφs : φ s ≠ 0 := (map_ne_zero_iff φ hinj).2 hs0
  have hφg0 : φ (charAlg k (⇑b) g0) = φ (AddMonoidAlgebra.of' k M c) * φ s := by
    rw [hg0, AddMonoidAlgebra.of'_apply, map_mul]
  have hφf0 : φ (charAlg k (⇑b) f0) = φ (AddMonoidAlgebra.of' k M c) * φ a := by
    rw [hf0, AddMonoidAlgebra.of'_apply, map_mul]
  have hzg : z * φ (charAlg k (⇑b) g0) = φ (charAlg k (⇑b) f0) := by
    rw [hφg0, hφf0, ← hzas]
    change φ a / φ s * (φ (AddMonoidAlgebra.of' k M c) * φ s) = _
    field_simp
  have hg0ne : φ (charAlg k (⇑b) g0) ≠ 0 := by
    rw [hφg0]
    exact mul_ne_zero (hcharne c) hφs
  by_cases hf0z : f0 = 0
  · have hz00 : z = 0 := by
      rw [hf0z, map_zero, map_zero] at hzg
      exact (mul_eq_zero.1 hzg).resolve_right hg0ne
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · rw [map_one, map_one]
      exact one_ne_zero
    · rw [map_one, map_one, inv_one]
      exact (hOO 1).2 hone.ge
    · rw [hz00, zero_mul, map_zero, map_zero]
  · have hg0z : g0 ≠ 0 := by
      intro h
      apply hg0ne
      rw [h, map_zero, map_zero]
    obtain ⟨i, f', hf', haf'⟩ := exists_X_pow_mul_of_ne_zero (0 : Fin (n + 1)) f0 hf0z
    obtain ⟨j, g', hg', hag'⟩ := exists_X_pow_mul_of_ne_zero (0 : Fin (n + 1)) g0 hg0z
    have hVf' : monomialValuation k p v (φ (charAlg k (⇑b) f')) = 0 :=
      monomialValuation_charAlg_eq_zero p v b 0 hb f' haf'
    have hVg' : monomialValuation k p v (φ (charAlg k (⇑b) g')) = 0 :=
      monomialValuation_charAlg_eq_zero p v b 0 hb g' hag'
    have hf'z : f' ≠ 0 := by
      rintro rfl
      apply hf0z
      rw [hf', mul_zero]
    have hg'z : g' ≠ 0 := by
      rintro rfl
      apply hg0z
      rw [hg', mul_zero]
    set q := φ (AddMonoidAlgebra.of' k M (b 0)) with hq
    have hqval : monomialValuation k p v q = 1 := by
      rw [hq, hvm, hb]
      simp
    have hqne : q ≠ 0 := hcharne _
    have hf0' : φ (charAlg k (⇑b) f0) = q ^ i * φ (charAlg k (⇑b) f') := by
      rw [hf', map_mul, map_mul, hΦX]
    have hg0' : φ (charAlg k (⇑b) g0) = q ^ j * φ (charAlg k (⇑b) g') := by
      rw [hg', map_mul, map_mul, hΦX]
    have hf0ne : φ (charAlg k (⇑b) f0) ≠ 0 := hΦne f0 hf0z
    have hzne : z ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hzg
      exact hf0ne hzg.symm
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne z hzne)
    have hval := congrArg (monomialValuation k p v) hzg
    rw [hf0', hg0', hmul, hmul, hmul] at hval
    have hqi := val_pow_aux (monomialValuation k p v) hone hmul q 1 hqval i
    have hqj := val_pow_aux (monomialValuation k p v) hone hmul q 1 hqval j
    rw [hqi, hqj, hVf', hVg', ← hm] at hval
    have hmj : m + (j : ℤ) = i := by
      norm_cast at hval
      omega
    have hm0 : 0 ≤ m := by
      rw [← hm] at hz0
      exact_mod_cast hz0
    refine ⟨MvPolynomial.X 0 ^ m.toNat * f', g', hΦne g' hg'z, ?_, ?_⟩
    · refine (hOO _).2 ?_
      have h1 := hmul (φ (charAlg k (⇑b) g')) (φ (charAlg k (⇑b) g'))⁻¹
      rw [mul_inv_cancel₀ (hΦne g' hg'z), hone, hVg', zero_add] at h1
      exact h1.le
    · have hi : i = j + m.toNat := by omega
      have : q ^ j * (z * φ (charAlg k (⇑b) g')) =
          q ^ j * φ (charAlg k (⇑b) (MvPolynomial.X 0 ^ m.toNat * f')) := by
        calc q ^ j * (z * φ (charAlg k (⇑b) g'))
            = z * (q ^ j * φ (charAlg k (⇑b) g')) := by ring
          _ = z * φ (charAlg k (⇑b) g0) := by rw [hg0']
          _ = φ (charAlg k (⇑b) f0) := hzg
          _ = q ^ i * φ (charAlg k (⇑b) f') := hf0'
          _ = q ^ j * (q ^ m.toNat * φ (charAlg k (⇑b) f')) := by rw [hi, pow_add]; ring
          _ = q ^ j * φ (charAlg k (⇑b) (MvPolynomial.X 0 ^ m.toNat * f')) := by
            rw [map_mul, map_mul, hΦX]
      exact mul_left_cancel₀ (pow_ne_zero j hqne) this

/-- **The toric divisors.** If the image of the local ring at `Γ` in `k(X_σ)` is the valuation
ring of the monomial valuation `v`, for a basis `b` of `M` dual to a basis of `N` starting with
`v`, then `ord_Γ(θ_b) = -1`. -/
private theorem ordForm_logForm_eq_neg_one {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {N : Type*} [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (v : N)
    [IsAddTorsionFree M] [IsDomain (AddMonoidAlgebra k M)]
    (P : AddSubmonoid M) (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    [IsIntegral (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    [IsLocallyNoetherian (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    [IsNormal (Spec (CommRingCat.of (supportedSubalgebra k P)))]
    (φ : AddMonoidAlgebra k M →+*
      (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField)
    (hφ : ∀ a : supportedSubalgebra k P, φ (a : AddMonoidAlgebra k M) =
      (Spec (CommRingCat.of (supportedSubalgebra k P))).presheaf.germ ⊤
        (genericPoint (Spec (CommRingCat.of (supportedSubalgebra k P)))) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom a))
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℤ M)
    (hb : ∀ i, p (b i) v = if i = 0 then 1 else 0)
    (Γ : Mori.PrimeDivisor (Spec (CommRingCat.of (supportedSubalgebra k P))))
    (hO : letI := φ.toAlgebra
      haveI := phi_isFractionRing P hP φ hφ
      ∀ x : (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField,
        x ∈ Set.range (algebraMap Γ.localRing
          (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField) ↔
          0 ≤ monomialValuation k p v x) :
    letI sX : Spec (CommRingCat.of (supportedSubalgebra k P)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k P)))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Γ.ordForm (Mori.RationalTopForms.toPluriForms sX
      (logForm k (Spec (CommRingCat.of (supportedSubalgebra k P))).functionField (⇑b))) = -1 := by
  letI sX : Spec (CommRingCat.of (supportedSubalgebra k P)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k P)))
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  haveI hFR := phi_isFractionRing P hP φ hφ
  let S := supportedSubalgebra k P
  let φ' : S →+* (Spec (CommRingCat.of S)).functionField :=
    φ.comp (supportedSubalgebra k P).val.toRingHom
  have hφ' : ∀ a : S, φ' a = (Spec (CommRingCat.of S)).presheaf.germ ⊤
      (genericPoint (Spec (CommRingCat.of S))) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) := hφ
  have hφk : ∀ c : k, φ (algebraMap k (AddMonoidAlgebra k M) c) = algebraMap k _ c :=
    fun c => phi_algebraMap φ' hφ' c
  have hinj : Function.Injective φ := phi_injective P hP φ hφ
  have hRK :
      Function.Injective (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) :=
    IsFractionRing.injective Γ.localRing _
  obtain ⟨hne, hmul⟩ :=
    monomialValuation_ne_top_and_mul (K := (Spec (CommRingCat.of S)).functionField) k p v
  have h0 : monomialValuation k p v (0 : (Spec (CommRingCat.of S)).functionField) = ⊤ := by
    rw [← map_zero (algebraMap (AddMonoidAlgebra k M) (Spec (CommRingCat.of S)).functionField),
      monomialValuation_algebraMap']
    simp [AddMonoidAlgebra.infDegree]
  have hvm : ∀ m : M, monomialValuation k p v (φ (AddMonoidAlgebra.of' k M m)) =
      ((p m v : ℤ) : WithTop ℤ) := by
    intro m
    exact monomialValuation_single k p v (one_mem _) m
  have hOO : ∀ x : (Spec (CommRingCat.of S)).functionField,
      x ∈ Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) ↔
        0 ≤ monomialValuation k p v x := hO
  have hchar : ∀ i, φ (AddMonoidAlgebra.of' k M (b i)) ∈
      Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField) := by
    intro i
    refine (hOO _).2 ?_
    rw [hvm, hb]
    split_ifs <;> simp
  have hsurj := exists_charAlg_representation_of_val_nonneg φ hinj p v b hb
    (Set.range (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField)) hne hmul hvm hOO
  have key := ordForm_logForm_of_range sX φ Γ b hφk hinj hchar hsurj
  rw [key]
  have h0ord : ∀ i : Fin (n + 1), i ≠ 0 → (Spec (CommRingCat.of S)).ord
      (φ (AddMonoidAlgebra.of' k M (b i))) Γ.genericPoint = 0 := by
    intro i hi
    obtain ⟨r, hr⟩ := hchar i
    rw [← hr]
    refine Mori.PrimeDivisor.ord_algebraMap_of_isUnit Γ ?_
    refine isUnit_of_val_eq_zero
      (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField)
      hRK (monomialValuation k p v) h0 hne hmul hOO ?_
    rw [hr, hvm, hb]
    simp [hi]
  have h1ord : (Spec (CommRingCat.of S)).ord (φ (AddMonoidAlgebra.of' k M (b 0)))
      Γ.genericPoint = 1 := by
    obtain ⟨r, hr⟩ := hchar 0
    rw [← hr]
    refine ord_algebraMap_of_irreducible Γ ?_
    refine irreducible_of_val_eq_one
      (algebraMap Γ.localRing (Spec (CommRingCat.of S)).functionField)
      hRK (monomialValuation k p v) h0 hne hmul hOO ?_
    rw [hr, hvm, hb]
    simp
  rw [Fin.sum_univ_succ, h1ord,
    Finset.sum_eq_zero (fun i _ => h0ord i.succ (Fin.succ_ne_zero i))]
  simp

private theorem toPluriForms_neg {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) {n : ℕ} (θ : Mori.RationalTopForms sX n) :
    Mori.RationalTopForms.toPluriForms sX (-θ) = -Mori.RationalTopForms.toPluriForms sX θ := by
  letI := Mori.functionFieldAlgebra sX
  have h := Mori.tprod_const_smul (K := X.functionField) (n := 1) (-1 : X.functionField)
    (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])
  simp only [pow_one, neg_one_smul] at h
  exact h

/-- The order of the logarithmic form does not depend on the basis. -/
private theorem ordForm_logForm_congr {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (sX : X ⟶ Spec (.of k))
    (φ : AddMonoidAlgebra k M →+* X.functionField) (Γ : Mori.PrimeDivisor X) {n : ℕ}
    (b b' : Module.Basis (Fin n) ℤ M) :
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Γ.ordForm (Mori.RationalTopForms.toPluriForms sX (logForm k X.functionField (⇑b'))) =
      Γ.ordForm (Mori.RationalTopForms.toPluriForms sX (logForm k X.functionField (⇑b))) := by
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  rcases logForm_basis_eq_or_eq_neg k X.functionField b b' with h | h
  · rw [h]
  · have h2 : (logForm k X.functionField (⇑b') : Mori.RationalTopForms sX n) =
        -(logForm k X.functionField (⇑b) : Mori.RationalTopForms sX n) := h
    have h3 := (congrArg (Mori.RationalTopForms.toPluriForms sX) h2).trans
      (toPluriForms_neg sX (logForm k X.functionField (⇑b) : Mori.RationalTopForms sX n))
    rw [h3, Mori.PrimeDivisor.ordForm_neg]

/-- The support of a prime divisor is the closure of its generic point. -/
private theorem coe_support_eq_closure' {X : Scheme.{u}} (E : Mori.PrimeDivisor X) :
    (E.idealSheaf.support : Set X) = closure {E.genericPoint} := by
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  have hc : IsClosed (Set.range E.idealSheaf.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact E.idealSheaf.support.isClosed
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have : genericPoint E.idealSheaf.subscheme ⤳ y :=
      (genericPoint_spec _).specializes (Set.mem_univ _)
    exact (specializes_iff_mem_closure).1 (this.map E.idealSheaf.subschemeι.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.2 ⟨genericPoint _, rfl⟩) hc

open scoped Classical in
/-- Let `M` and `N` be abelian groups with `N` free of finite rank, `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a
perfect pairing, `k` a field, `𝕜` a linearly ordered field and `σ ⊆ 𝕜 ⊗[ℤ] N` a salient rational
polyhedral cone. Let `P = toricMonoid 𝕜 p σ` be the monoid of `m ∈ M` nonnegative on `σ`,
`A = supportedSubalgebra k P` the subalgebra of `AddMonoidAlgebra k M` spanned by the characters of
`P`, and `X = affineToricVariety k 𝕜 p σ = Spec A`, assumed integral and locally Noetherian, with
function field `K`, a `k`-algebra through the structure map `X → Spec k`. Let `b` be a basis of `M`
indexed by `Fin n`, and let `φ : AddMonoidAlgebra k M →+* K` be a ring homomorphism agreeing on `A`
with the map `A ≅ Γ(X, 𝒪_X) → K` taking a global section to its germ at the generic point of `X`.
Then for every prime divisor `Γ` of `X`, the order `Mori.PrimeDivisor.ordForm` along `Γ` of the
logarithmic form `logForm k K b`, formed in `K` through `φ`, is `-1` if the ideal sheaf of `Γ` is
`toricDivisor k 𝕜 p σ ρ` for some `ρ` with `PointedCone.IsRayOf p ρ σ`, and `0` otherwise. -/
@[mmp "lem_tsr_toric_log_form_order"]
public theorem PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (φ : AddMonoidAlgebra k M →+*
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra k M) =
        (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    (Γ : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    letI sX : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Mori.PrimeDivisor.ordForm Γ
        (Mori.RationalTopForms.toPluriForms sX
          (logForm k (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) =
      if ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
          Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
        then -1 else 0 := by
  classical
  haveI hMfree : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI hMtf : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI hnormal : IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs
  have hP := exists_mem_toricMonoid_sub_eq p hσ hσs
  by_cases h : ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
  · rw [if_pos h]
    obtain ⟨ρ, hρ, hΓρ⟩ := h
    obtain ⟨v, ⟨hv, hρv⟩, -⟩ := hρ.existsUnique_primitive_generator hσ hσs
    obtain ⟨n', e, he0⟩ := PointedCone.IsRayOf.exists_basis_apply_zero_eq hρ ⟨hv, hρv⟩
    obtain ⟨b', hb'⟩ := exists_basis_apply_eq_ite p e
    rw [he0] at hb'
    have hn : n = n' + 1 := by
      have := Fintype.card_congr (b.indexEquiv b')
      simpa using this
    subst hn
    have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
      obtain ⟨m, _, hm'⟩ := hρ.1
      rw [hm']
      exact Set.inter_subset_left
    haveI hprime := isPrime_orbitIdeal k 𝕜 p hF
    have hgen : Γ.genericPoint = (⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
        (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ :
        PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) := by
      have h1 := congrArg (fun I : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData =>
        (I.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) hΓρ
      simp only [toricDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
      rw [coe_support_eq_closure' Γ] at h1
      refine (inseparable_iff_closure_eq.2 ?_).eq
      rw [h1]
      exact (PrimeSpectrum.closure_singleton
        (⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ :
          PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).symm
    have hO : letI := φ.toAlgebra
        haveI := phi_isFractionRing (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hP φ hφ
        ∀ x : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField,
          x ∈ Set.range (algebraMap Γ.localRing
            (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField) ↔
            0 ≤ monomialValuation k p v x := by
      letI := φ.toAlgebra
      haveI := phi_isFractionRing (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hP φ hφ
      change ∀ x : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField, _ ↔ _
      intro x
      let S := supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
      let φ' : S →+* (Spec (CommRingCat.of S)).functionField :=
        φ.comp (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom
      have hφ' : ∀ a : S, φ' a = (Spec (CommRingCat.of S)).presheaf.germ ⊤
          (genericPoint (Spec (CommRingCat.of S))) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) := hφ
      have hinj : Function.Injective φ :=
        phi_injective (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hP φ hφ
      have hφ'inj : Function.Injective φ' := hinj.comp Subtype.val_injective
      rw [mem_range_stalk_iff Γ φ' hφ' x]
      have hloc := PointedCone.IsRayOf.localization_eq_setOf_monomialValuation_nonneg p hσ hρ
        hv hρv k (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField
      have hasI : (show PrimeSpectrum S from Γ.genericPoint).asIdeal =
          orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) :=
        congrArg PrimeSpectrum.asIdeal hgen
      rw [hasI]
      have hmem := Set.ext_iff.1 hloc x
      have hs0 : ∀ s : S, s ∉ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) →
          φ' s ≠ 0 := by
        intro s hs h0
        have : s = 0 := hφ'inj (h0.trans (map_zero φ').symm)
        exact hs (this ▸ Ideal.zero_mem _)
      constructor
      · rintro ⟨a, s, hs, hx⟩
        refine hmem.1 ⟨a, s, hs, ?_⟩
        change x = φ' a * (φ' s)⁻¹
        rw [← hx]
        field_simp [hs0 s hs]
      · intro hx
        obtain ⟨a, s, hs, hx'⟩ := hmem.2 hx
        refine ⟨a, s, hs, ?_⟩
        change x = φ' a * (φ' s)⁻¹ at hx'
        rw [hx']
        field_simp [hs0 s hs]
    exact (ordForm_logForm_congr _ φ Γ b b').symm.trans
      (ordForm_logForm_eq_neg_one p v (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hP φ hφ b' hb' Γ
        hO)
  · rw [if_neg h]
    refine ordForm_logForm_eq_zero (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hP φ hφ b Γ ?_
    intro u hu hmem
    apply h
    refine PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor p hσ hσs
      Γ ?_
    rw [Set.disjoint_left]
    intro x hx hxr
    rw [coe_support_eq_closure' Γ] at hx
    have hle : (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p
        (σ : Set (𝕜 ⊗[ℤ] N)))) from Γ.genericPoint).asIdeal ≤
        (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p
          (σ : Set (𝕜 ⊗[ℤ] N)))) from x).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).2 (specializes_iff_mem_closure.2 hx)
    obtain ⟨q, rfl⟩ := hxr
    have h1 := hle hmem
    have h2 : AddMonoidAlgebra.single u (1 : k) ∈ q.asIdeal := h1
    have hunit : IsUnit (AddMonoidAlgebra.single u (1 : k)) :=
      isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-u) 1, by
        rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def]⟩
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hunit)

end MMP

end
