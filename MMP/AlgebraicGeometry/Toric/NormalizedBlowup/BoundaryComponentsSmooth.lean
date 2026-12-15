module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.AlgebraicGeometry.Toric.Smooth.SmoothOfSmoothCone
public import MMP.Analysis.Convex.RationalCone.HullBasisRays
public import MMP.AlgebraicGeometry.Toric.OrbitIdealPrime
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeDivisorOutsideTorus
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.RingTheory.MvPolynomial.MonoidAlgebra
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Boundary divisors of a smooth normalized blow-up are smooth

Let `σ ⊆ N_ℝ` be a cone, `A ⊆ P_σ` a finite nonempty set of lattice points whose linearity
subdivision `Σ_A` is a smooth fan, and `π : X_{σ,A} → X_σ` the normalized blow-up of `X_σ` along
the monomial ideal `I_A`. Every prime divisor `D` of `X_{σ,A}` lying in the complement of
`π⁻¹(ι_σ(T_N))` is smooth over `ℂ`: on each chart `X_{σ_a} ≅ 𝔸^r × 𝔾_m^{n-r}` it is a coordinate
hyperplane `V(x_i)`, whose reduced structure is `𝔸^{r-1} × 𝔾_m^{n-r}`.

## Main results

* `PointedCone.IsRationalPolyhedral.isSmoothScheme_primeDivisor_normalizedBlowUp`: a prime
  divisor of `X_{σ,A}` disjoint from `π⁻¹(ι_σ(T_N))`, with its reduced closed subscheme
  structure, is smooth over `ℂ`.

## Implementation notes

The lattice `N` is a free `ℤ`-module of finite rank, perfectly paired with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and the reals are replaced by an arbitrary linearly ordered field `𝕜`.
A cone is a salient rational polyhedral pointed cone. The fan `Σ_A` is
`linearitySubdivision 𝕜 p σ A hA`, and it is smooth when each of its cones is
`PointedCone.IsSmooth`.

The ideal sheaf `I_A` on `X_σ = Spec ℂ[P_σ]` is the one whose global sections are the monomial
ideal of `A`, and `π = normalizedBlowUp I_A hI` is the normalization of the blow-up of `X_σ` along
`I_A`. The structure morphism of `X_{σ,A}` over `ℂ` is `π` followed by `Spec` of the algebra map
`ℂ → ℂ[P_σ]`. A prime divisor is an `AlgebraicGeometry.PrimeDivisor`, an integral closed subscheme,
and its smoothness over `ℂ` is `Mori.IsSmoothScheme` of the composite of its closed immersion with
that structure morphism. The torus `T_N = Spec ℂ[M]` maps to `X_σ` by `Spec` of the inclusion
`ℂ[P_σ] ⊆ ℂ[M]`, and the condition on `D` is that its support misses the preimage under `π` of the
image of this map. Since `Spec ℂ` lives in `Type`, the lattice `M` does too.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open CategoryTheory AlgebraicGeometry TensorProduct

public section

universe u

namespace MMP

section CoordinateAlgebra

open MvPolynomial

private lemma single_mem_supportedSubalgebra' {k M : Type*} [CommRing k] [AddMonoid M]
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

/-- The localization statement for an abstract algebra map `φ` with prescribed values on the
variables. -/
private theorem isLocalization_away_aux' {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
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
      ⟨⟨AddMonoidAlgebra.single (-m0) 1, single_mem_supportedSubalgebra' P hnm0P 1⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hval, aeval_of'_prod_X, ← hm0,
      AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  · intro z
    have hs : aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i))
        (∏ i ∈ sᶜ, X i : MvPolynomial ι k) = AddMonoidAlgebra.single m0 1 :=
      aeval_of'_prod_X b sᶜ
    have key : ∀ x ∈ Submodule.span k ((fun m => (AddMonoidAlgebra.single m 1 :
        AddMonoidAlgebra k M)) '' (P : Set M)),
        ∃ (n : ℕ) (p : MvPolynomial ι k), x * (AddMonoidAlgebra.single m0 (1 : k)) ^ n
          = aeval (R := k) (fun i => AddMonoidAlgebra.of' k M (b i)) p := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        obtain ⟨a, ha, rfl⟩ := (hP m).1 hm
        obtain ⟨n, d, hd⟩ := Finsupp.exists_linearCombination_nat_eq_add_nsmul_sum_compl b s a ha
        refine ⟨n, monomial d 1, ?_⟩
        rw [aeval_of'_monomial, hd, AddMonoidAlgebra.single_pow]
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
    rw [aeval_of'_injective (b.linearIndependent.restrict_scalars' ℕ) h'']

private lemma mem_toricMonoid_iff' {𝕜 N M ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup N] [AddCommGroup M] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (b : ι → N)
    (s : Set ι) (m : M) :
    m ∈ toricMonoid 𝕜 p (_root_.PointedCone.hull 𝕜 ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' s) :
      Set (𝕜 ⊗[ℤ] N)) ↔ ∀ i ∈ s, 0 ≤ ((p m (b i) : ℤ) : 𝕜) := by
  show (1 : 𝕜) ⊗ₜ[ℤ] m ∈ _root_.PointedCone.dual _ _ ↔ _
  rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
  simp

/-- Description of the monoid of a smooth cone through the basis `c` of `M` dual to `b`. -/
private lemma exists_mem_toricMonoid_iff' {𝕜 N M : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [AddCommGroup M] {n : ℕ}
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (b : Module.Basis (Fin n) ℤ N) (r : ℕ) :
    ∃ c : Module.Basis (Fin n) ℤ M, (∀ j k, p (c j) (b k) = if j = k then 1 else 0) ∧
      ∀ m, m ∈ toricMonoid 𝕜 p (_root_.PointedCone.hull 𝕜
          ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N)) ↔
        ∃ a : Fin n → ℤ, (∀ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r), 0 ≤ a i) ∧
          m = ∑ i, a i • c i := by
  classical
  let e : M ≃ₗ[ℤ] Module.Dual ℤ N :=
    LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
  let c : Module.Basis (Fin n) ℤ M := b.dualBasis.map e.symm
  have hc : ∀ i, p (c i) = b.dualBasis i := by
    intro i; simp [c, e]
  have hrepr : ∀ m : M, m = ∑ i, p m (b i) • c i := by
    intro m
    apply e.injective
    have h1 : e m = ∑ i, p m (b i) • b.dualBasis i := by
      simpa [e] using (b.sum_dual_apply_smul_coord (p m)).symm
    rw [h1]
    simp only [map_sum, map_smul, c]
    simp
  have hcoef : ∀ (a : Fin n → ℤ) (j : Fin n), p (∑ i, a i • c i) (b j) = a j := by
    intro a j
    simp [hc, Finset.sum_apply, Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
  refine ⟨c, fun j k => ?_, fun m => ?_⟩
  · rw [hc, Module.Basis.dualBasis_apply_self]
    simp [eq_comm]
  · rw [mem_toricMonoid_iff']
    simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      refine ⟨fun i => p m (b i), fun i hi => ?_, hrepr m⟩
      have := hm i hi
      simpa using this
    · rintro ⟨a, ha, rfl⟩ i hi
      rw [hcoef]
      have := ha i hi
      exact_mod_cast this

/-- `q - q(X_i = 0)` is a multiple of `X_i`. -/
private theorem sub_aeval_mem_span {R ι : Type*} [CommRing R] [DecidableEq ι] (i : ι)
    (q : MvPolynomial ι R) :
    q - aeval (R := R) (fun j => if j = i then (0 : MvPolynomial ι R) else X j) q ∈
      Ideal.span {(X i : MvPolynomial ι R)} := by
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ R (Ideal.span {(X i : MvPolynomial ι R)})).comp
      (aeval (R := R) (fun j => if j = i then (0 : MvPolynomial ι R) else X j)) =
      Ideal.Quotient.mkₐ R (Ideal.span {(X i : MvPolynomial ι R)}) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    by_cases h : j = i
    · subst h
      simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    · simp [h]
  exact (AlgHom.congr_fun this q).symm

/-- The quotient of a smooth algebra, which is a localization of a polynomial ring away from a
polynomial not involving `X_i`, by the image of `X_i` is smooth: it is a retract. -/
private theorem smooth_quotient_span {R ι : Type*} [CommRing R] [DecidableEq ι] (i : ι)
    (y : MvPolynomial ι R)
    (hy : aeval (R := R) (fun j => if j = i then (0 : MvPolynomial ι R) else X j) y = y)
    (B : Type*) [CommRing B] [Algebra (MvPolynomial ι R) B] [Algebra R B]
    [IsScalarTower R (MvPolynomial ι R) B] [IsLocalization.Away y B] [Algebra.Smooth R B] :
    Algebra.Smooth R (B ⧸ Ideal.span {algebraMap (MvPolynomial ι R) B (X i)}) := by
  set x : B := algebraMap (MvPolynomial ι R) B (X i) with hx
  set I : Ideal B := Ideal.span {x} with hI
  set e : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval (R := R) (fun j => if j = i then (0 : MvPolynomial ι R) else X j) with he
  have hyu : IsUnit (algebraMap (MvPolynomial ι R) B y) := IsLocalization.Away.algebraMap_isUnit y
  let e' : MvPolynomial ι R →+* B := (algebraMap (MvPolynomial ι R) B).comp e.toRingHom
  have he'y : IsUnit (e' y) := by
    show IsUnit (algebraMap (MvPolynomial ι R) B (e y))
    rw [he, hy]; exact hyu
  let ev : B →+* B := IsLocalization.Away.lift y he'y
  have hev : ∀ q, ev (algebraMap (MvPolynomial ι R) B q) = algebraMap (MvPolynomial ι R) B (e q) :=
    fun q => IsLocalization.Away.lift_eq y he'y q
  let evA : B →ₐ[R] B :=
    { ev with
      commutes' := fun r => by
        have : algebraMap R B r = algebraMap (MvPolynomial ι R) B (C r) := by
          rw [IsScalarTower.algebraMap_apply R (MvPolynomial ι R) B, MvPolynomial.algebraMap_eq]
        show ev (algebraMap R B r) = algebraMap R B r
        rw [this, hev]
        simp }
  have hevx : evA x = 0 := by
    show ev (algebraMap (MvPolynomial ι R) B (X i)) = 0
    rw [hev]; simp [he]
  have hker : ∀ b ∈ I, evA b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    simp [hevx]
  let s : B ⧸ I →ₐ[R] B := Ideal.Quotient.liftₐ I evA hker
  have hsec : ∀ b : B, Ideal.Quotient.mk I (evA b) = Ideal.Quotient.mk I b := by
    intro b
    rw [Ideal.Quotient.eq]
    obtain ⟨⟨q, _, k, rfl⟩, hq⟩ := IsLocalization.surj (Submonoid.powers y) b
    simp only at hq
    have h1 : (evA b - b) * algebraMap (MvPolynomial ι R) B (y ^ k) ∈ I := by
      have : (evA b - b) * algebraMap (MvPolynomial ι R) B (y ^ k) =
          algebraMap (MvPolynomial ι R) B (e q - q) := by
        rw [sub_mul, map_sub, ← hq]
        have h2 : evA (b * algebraMap (MvPolynomial ι R) B (y ^ k)) =
            algebraMap (MvPolynomial ι R) B (e q) := by
          rw [hq]; exact hev q
        have h3 : evA (algebraMap (MvPolynomial ι R) B (y ^ k)) =
            algebraMap (MvPolynomial ι R) B (y ^ k) := by
          show ev _ = _
          rw [hev, map_pow, hy]
        rw [map_mul, h3] at h2
        rw [h2]
      rw [this]
      have h5 := sub_aeval_mem_span (R := R) i q
      rw [← he] at h5
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h5
      have : e q - q = -(c * X i) := by rw [hc]; ring
      rw [this, map_neg, map_mul]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    have hu : IsUnit (algebraMap (MvPolynomial ι R) B (y ^ k)) := by
      rw [map_pow]; exact hyu.pow k
    obtain ⟨u, hu⟩ := hu
    have := Ideal.mul_mem_right (↑u⁻¹ : B) I h1
    rw [← hu, mul_assoc] at this
    simpa using this
  haveI : Algebra.FinitePresentation R (B ⧸ I) :=
    Algebra.FinitePresentation.quotient (R := R) (A := B) (I := I) ⟨{x}, by simp [hI]⟩
  haveI : Algebra.FormallySmooth R (B ⧸ I) := by
    refine Algebra.FormallySmooth.of_split (P := B) (Ideal.Quotient.mkₐ R I)
      ((Ideal.Quotient.mkₐ R _).comp s) ?_
    refine AlgHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_id, id_eq]
    show (Ideal.Quotient.mk I) (evA b) = _
    exact hsec b
  exact ⟨‹_›, ‹_›⟩

/-- For a smooth cone `τ = cone(e_j : j < r)`, the quotient of `ℂ[P_τ]` by the orbit ideal of the
ray `ρ_i = ℝ_{≥0} e_i` is smooth over `ℂ`. -/
private theorem smooth_quotient_orbitIdeal {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {M : Type} [AddCommGroup M] {n : ℕ}
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (b : Module.Basis (Fin n) ℤ N) {r : ℕ} (hr : r ≤ n)
    {i : Fin n} (hi : (i : ℕ) < r) :
    Algebra.Smooth ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (_root_.PointedCone.hull 𝕜
        ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N))) ⧸
      orbitIdeal ℂ 𝕜 p (_root_.PointedCone.hull 𝕜
        ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N))
        (_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} : Set (𝕜 ⊗[ℤ] N))) := by
  classical
  obtain ⟨c, hcb, hP⟩ := exists_mem_toricMonoid_iff' (𝕜 := 𝕜) p b r
  set P := toricMonoid 𝕜 p (_root_.PointedCone.hull 𝕜
        ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N)) with hPdef
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < r) with hs
  have hmemP : ∀ m : M, m ∈ P ↔ ∀ j : Fin n, (j : ℕ) < r → 0 ≤ p m (b j) := by
    intro m
    rw [hPdef, mem_toricMonoid_iff']
    simp only [Set.mem_setOf_eq]
    refine forall₂_congr fun j _ => ?_
    exact Int.cast_nonneg_iff
  have hcP : ∀ j : Fin n, c j ∈ P := by
    intro j
    rw [hmemP]
    intro k _
    rw [hcb]; split_ifs <;> simp
  have hmem : ∀ j, AddMonoidAlgebra.of' ℂ M (c j) ∈ supportedSubalgebra ℂ P := by
    intro j
    have := single_mem_supportedSubalgebra' (k := ℂ) P (hcP j) 1
    simpa [AddMonoidAlgebra.of'_apply] using this
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] supportedSubalgebra ℂ P :=
    aeval (fun j => ⟨AddMonoidAlgebra.of' ℂ M (c j), hmem j⟩)
  have hφ : ∀ j, (φ (X j) : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M (c j) := by
    intro j; simp [φ, aeval_X]
  have hloc := isLocalization_away_aux' c s P hP φ hφ
  letI : Algebra (MvPolynomial (Fin n) ℂ) (supportedSubalgebra ℂ P) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) (supportedSubalgebra ℂ P) :=
    IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  haveI : Algebra.Smooth ℂ (supportedSubalgebra ℂ P) := by
    have hS := PointedCone.IsSmooth.smooth_affineToricVariety (k := ℂ) (𝕜 := 𝕜) p
      (σ := _root_.PointedCone.hull 𝕜
        ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r})) ⟨n, b, r, hr, rfl⟩
    rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at hS
    exact RingHom.smooth_algebraMap.1 hS
  have hy : aeval (R := ℂ) (fun j => if j = i then (0 : MvPolynomial (Fin n) ℂ) else X j)
      (∏ j ∈ sᶜ, X j : MvPolynomial (Fin n) ℂ) = ∏ j ∈ sᶜ, X j := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ i := by
      rintro rfl
      rw [Finset.mem_compl, hs, Finset.mem_filter] at hj
      exact hj ⟨Finset.mem_univ _, hi⟩
    simp [this]
  have key := smooth_quotient_span (R := ℂ) i (∏ j ∈ sᶜ, X j : MvPolynomial (Fin n) ℂ) hy
    (supportedSubalgebra ℂ P)
  have hI : orbitIdeal ℂ 𝕜 p (_root_.PointedCone.hull 𝕜
        ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N))
        (_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] b i} : Set (𝕜 ⊗[ℤ] N)) =
      Ideal.span {algebraMap (MvPolynomial (Fin n) ℂ) (supportedSubalgebra ℂ P) (X i)} := by
    apply le_antisymm
    · rw [orbitIdeal, Ideal.span_le]
      rintro z ⟨m, ⟨hm, u, hu, hne⟩, hz⟩
      rw [SetLike.mem_coe, _root_.PointedCone.hull, Submodule.mem_span_singleton] at hu
      obtain ⟨⟨t, ht⟩, rfl⟩ := hu
      have h : (⟨t, ht⟩ : {c : 𝕜 // 0 ≤ c}) • ((1 : 𝕜) ⊗ₜ[ℤ] b i) =
          t • ((1 : 𝕜) ⊗ₜ[ℤ] b i) := rfl
      rw [h, map_smul, LinearMap.smul_apply] at hne
      have hmi : p m (b i) ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      have hm0 := (hmemP m).1 hm i hi
      have hm1 : 1 ≤ p m (b i) := by omega
      have hm' : m - c i ∈ P := by
        rw [hmemP]
        intro j hj
        have := (hmemP m).1 hm j hj
        rw [map_sub, LinearMap.sub_apply, hcb]
        split_ifs with h
        · subst h; omega
        · omega
      refine Ideal.mem_span_singleton.2 ⟨⟨AddMonoidAlgebra.single (m - c i) 1,
        single_mem_supportedSubalgebra' P hm' 1⟩, ?_⟩
      apply Subtype.ext
      change (z : AddMonoidAlgebra ℂ M) = (φ (X i) : AddMonoidAlgebra ℂ M) *
        AddMonoidAlgebra.single (m - c i) 1
      rw [hφ, ← hz]
      simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      abel
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change φ (X i) ∈ _
      refine Ideal.subset_span ⟨c i, ⟨hcP i, (1 : 𝕜) ⊗ₜ[ℤ] b i, ?_, ?_⟩, (hφ i).symm⟩
      · exact _root_.PointedCone.subset_hull rfl
      · have : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] b i) ((1 : 𝕜) ⊗ₜ[ℤ] c i) =
            ((p (c i) (b i) : ℤ) : 𝕜) := by simp
        rw [this, hcb]
        simp
  rw [hI]
  exact key

end CoordinateAlgebra

/-- A prime divisor of an affine scheme `Spec B` with generic point `q` is, as a closed subscheme,
`Spec (B ⧸ q)`. -/
private theorem exists_iso_spec_quotient_genericPoint {B : Type u} [CommRing B]
    (E : PrimeDivisor (Spec (.of B))) :
    ∃ e : E.idealSheaf.subscheme ≅ Spec (.of (B ⧸ (E.genericPoint : PrimeSpectrum B).asIdeal)),
      E.idealSheaf.subschemeι = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1 (inferInstance :
    IsClosedImmersion E.idealSheaf.subschemeι)
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  haveI : Nonempty (Spec (.of (B ⧸ I))) := ⟨e.hom.base (Classical.arbitrary _)⟩
  haveI : IsIntegral (Spec (.of (B ⧸ I))) :=
    isIntegral_of_isOpenImmersion e.inv
  haveI : IsDomain (B ⧸ I) := (affine_isIntegral_iff (CommRingCat.of (B ⧸ I))).1 inferInstance
  haveI hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance
  have hrange : Set.range E.idealSheaf.subschemeι = PrimeSpectrum.zeroLocus (I : Set B) := by
    have h0 := range_comap_of_surjective (B ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at h0
    rw [← h0, he]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.hom y, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.inv.base y, ?_⟩
      have h2 : e.hom.base (e.inv.base y) = y := by
        exact Scheme.inv_hom_apply e y
      show (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).base (e.hom.base (e.inv.base y)) = _
      rw [h2]; rfl
  set q : PrimeSpectrum B := E.genericPoint with hqdef
  have hsupp : Set.range E.idealSheaf.subschemeι = closure ({q} : Set (PrimeSpectrum B)) := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact E.support_eq_closure
  have hq : q.asIdeal = I := by
    rw [hsupp, PrimeSpectrum.closure_singleton] at hrange
    apply le_antisymm
    · have : (⟨I, hIp⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.zeroLocus (I : Set B) :=
        (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
      rw [← hrange] at this
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 this
    · have : q ∈ PrimeSpectrum.zeroLocus (q.asIdeal : Set B) :=
        (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
      rw [hrange] at this
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 this
  subst hq
  exact ⟨e, he⟩

/-- A prime divisor of `Spec B` whose generic point has smooth quotient is smooth. -/
private theorem smooth_primeDivisor_spec {k : Type u} [CommRing k] {B : Type u} [CommRing B]
    [Algebra k B] (E : PrimeDivisor (Spec (.of B)))
    [Algebra.Smooth k (B ⧸ (E.genericPoint : PrimeSpectrum B).asIdeal)] :
    Smooth (E.idealSheaf.subschemeι ≫ Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  obtain ⟨e, he⟩ := exists_iso_spec_quotient_genericPoint E
  rw [he, Category.assoc, ← Spec.map_comp]
  refine MorphismProperty.comp_mem _ _ _ (inferInstance) ?_
  have : (CommRingCat.ofHom (algebraMap k B)) ≫ (CommRingCat.ofHom (Ideal.Quotient.mk
      (E.genericPoint : PrimeSpectrum B).asIdeal)) = CommRingCat.ofHom (algebraMap k
        (B ⧸ (E.genericPoint : PrimeSpectrum B).asIdeal)) := by
    ext x; rfl
  rw [this, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-- **Prime divisors of a smooth affine toric variety that are toric divisors are smooth.** -/
private theorem smooth_primeDivisor_affineToricVariety {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hτ : PointedCone.IsSmooth τ)
    (E : PrimeDivisor (affineToricVariety ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hρ : PointedCone.IsRayOf p ρ τ)
    (hE : E.idealSheaf = toricDivisor ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))) :
    Smooth (E.idealSheaf.subschemeι ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))))) := by
  classical
  haveI : IsAddTorsionFree M := by
    haveI : Module.Free ℤ M :=
      Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (τ : Set (𝕜 ⊗[ℤ] N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI hprime := isPrime_orbitIdeal ℂ 𝕜 p hF
  have hq : (E.genericPoint : PrimeSpectrum (supportedSubalgebra ℂ
        (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))).asIdeal =
      orbitIdeal ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    set q : PrimeSpectrum (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) :=
      E.genericPoint with hqdef
    have hsupp0 : (E.idealSheaf.support : Set (affineToricVariety ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) =
        closure ({E.genericPoint} : Set (affineToricVariety ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) :=
      E.support_eq_closure
    have hsupp : (E.idealSheaf.support : Set (affineToricVariety ℂ 𝕜 p
        (τ : Set (𝕜 ⊗[ℤ] N)))) = PrimeSpectrum.zeroLocus (q.asIdeal : Set _) := by
      rw [hsupp0, ← PrimeSpectrum.closure_singleton]
      rfl
    rw [hE] at hsupp
    simp only [toricDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsupp
    have hsupp2 : PrimeSpectrum.zeroLocus (orbitIdeal ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))
        (ρ : Set (𝕜 ⊗[ℤ] N)) : Set (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) =
        PrimeSpectrum.zeroLocus (q.asIdeal : Set (supportedSubalgebra ℂ
          (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) := hsupp
    clear hsupp hsupp0
    apply le_antisymm
    · have : (⟨orbitIdeal ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ :
          PrimeSpectrum (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) ∈
          PrimeSpectrum.zeroLocus (orbitIdeal ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))
            (ρ : Set (𝕜 ⊗[ℤ] N)) : Set _) := (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
      rw [hsupp2] at this
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 this
    · have : q ∈ PrimeSpectrum.zeroLocus (q.asIdeal : Set _) :=
        (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
      rw [← hsupp2] at this
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 this
  obtain ⟨n, b, r, hr, rfl⟩ := hτ
  obtain ⟨i, hi, rfl⟩ := (PointedCone.bijOn_hull_basis_isRayOf (R := ℤ) (𝕜 := 𝕜) p b
    {i : Fin n | (i : ℕ) < r}).surjOn hρ
  haveI : Algebra.Smooth ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (_root_.PointedCone.hull 𝕜
      ((fun i => (1 : 𝕜) ⊗ₜ[ℤ] b i) '' {i : Fin n | (i : ℕ) < r}) : Set (𝕜 ⊗[ℤ] N))) ⧸
      (E.genericPoint : PrimeSpectrum _).asIdeal) := by
    rw [hq]
    exact smooth_quotient_orbitIdeal p b hr hi
  exact smooth_primeDivisor_spec (k := ℂ) E

section Restriction

open CategoryTheory.Limits

/-- An ideal sheaf with reduced subscheme equals its radical. -/
private theorem idealSheaf_eq_radical {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : I = I.radical := by
  refine le_antisymm I.le_radical ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have : IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := inferInstance
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn⟩

/-- The ideal sheaf of a prime divisor restricted along an open immersion. -/
private theorem ker_pullback_fst_primeDivisorMap {X Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (E : PrimeDivisor Y) :
    (pullback.fst g (OpenWeilRestriction.primeDivisorMap g E).idealSheaf.subschemeι).ker =
      E.idealSheaf := by
  set D := OpenWeilRestriction.primeDivisorMap g E with hD
  haveI : IsIntegral D.idealSheaf.subscheme := D.integral
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  have hK : (pullback.fst g D.idealSheaf.subschemeι).ker = D.idealSheaf.comap g := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  rw [hK]
  haveI : IsReduced (D.idealSheaf.comap g).subscheme := by
    haveI : IsReduced (pullback g D.idealSheaf.subschemeι) :=
      isReduced_of_isOpenImmersion (pullback.snd g D.idealSheaf.subschemeι)
    exact isReduced_of_isOpenImmersion (D.idealSheaf.comapIso g).hom
  rw [idealSheaf_eq_radical (D.idealSheaf.comap g), idealSheaf_eq_radical E.idealSheaf,
    ← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_comap]
  show g ⁻¹' (D.idealSheaf.support : Set X) = (E.idealSheaf.support : Set Y)
  have h1 : (D.idealSheaf.support : Set X) = closure {D.genericPoint} := D.support_eq_closure
  have h2 : (E.idealSheaf.support : Set Y) = closure {E.genericPoint} := E.support_eq_closure
  rw [h1, h2, OpenWeilRestriction.genericPoint_primeDivisorMap g E,
    g.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]

/-- Smoothness of the restriction of a closed prime divisor to the image of an open immersion. -/
private theorem smooth_pullback_snd_primeDivisorMap {X Y T : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (E : PrimeDivisor Y) (S : X ⟶ T)
    (hS : Smooth (E.idealSheaf.subschemeι ≫ g ≫ S)) :
    Smooth (pullback.snd g (OpenWeilRestriction.primeDivisorMap g E).idealSheaf.subschemeι ≫
      (OpenWeilRestriction.primeDivisorMap g E).idealSheaf.subschemeι ≫ S) := by
  set D := OpenWeilRestriction.primeDivisorMap g E with hD
  have h : (pullback.fst g D.idealSheaf.subschemeι).ker = E.idealSheaf.subschemeι.ker := by
    rw [ker_pullback_fst_primeDivisorMap, Scheme.IdealSheafData.ker_subschemeι]
  haveI := IsClosedImmersion.isIso_lift (pullback.fst g D.idealSheaf.subschemeι)
    E.idealSheaf.subschemeι h
  set l := IsClosedImmersion.lift (pullback.fst g D.idealSheaf.subschemeι) E.idealSheaf.subschemeι
    h.le with hl
  have hfac : l ≫ pullback.fst g D.idealSheaf.subschemeι = E.idealSheaf.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have e1 : pullback.snd g D.idealSheaf.subschemeι ≫ D.idealSheaf.subschemeι ≫ S =
      inv l ≫ (E.idealSheaf.subschemeι ≫ g ≫ S) := by
    rw [← hfac, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      ← pullback.condition, Category.assoc]
  rw [e1]
  exact MorphismProperty.comp_mem _ _ _ inferInstance hS

/-- The image of an open subscheme composed with an isomorphism is the open set. -/
private theorem range_iso_comp_opens_ι {X Y : Scheme.{0}} {U : X.Opens} (e : Y ≅ U.toScheme) :
    Set.range (e.hom ≫ U.ι) = (U : Set X) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.hom y).2
  · intro hx
    refine ⟨e.inv.base ⟨x, hx⟩, ?_⟩
    have h2 : e.hom.base (e.inv.base ⟨x, hx⟩) = ⟨x, hx⟩ := Scheme.inv_hom_apply e _
    show U.ι (e.hom.base (e.inv.base ⟨x, hx⟩)) = x
    rw [h2]
    rfl

/-- A morphism from an empty scheme is smooth. -/
private theorem smooth_of_isEmpty {X Y : Scheme.{0}} (f : X ⟶ Y) [IsEmpty X] : Smooth f := by
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0})
    (Scheme.openCoverOfIsOpenCover X (fun _ : PEmpty.{1} => (⊥ : X.Opens)) ?_) fun i => i.elim
  unfold TopologicalSpace.IsOpenCover
  ext x
  exact isEmptyElim x

/-- A prime divisor is smooth over `T` as soon as its restrictions to the open immersions of a
family, whose images cover the ambient scheme, are smooth. -/
private theorem smooth_primeDivisor_of_cover {X T : Scheme.{0}} (D : PrimeDivisor X) (S : X ⟶ T)
    {J : Type} (U : J → X.Opens) (hcov : ⨆ a, U a = ⊤) (W : J → Scheme.{0})
    (g : ∀ a, W a ⟶ X) [∀ a, IsOpenImmersion (g a)] (hrg : ∀ a, Set.range (g a) = U a)
    (h : ∀ a, D.genericPoint ∈ Set.range (g a) →
      Smooth (pullback.snd (g a) D.idealSheaf.subschemeι ≫ D.idealSheaf.subschemeι ≫ S)) :
    Smooth (D.idealSheaf.subschemeι ≫ S) := by
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hV : ⨆ a, D.idealSheaf.subschemeι ⁻¹ᵁ U a = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{0}) _ hV).2 fun a => ?_
  by_cases hη : D.genericPoint ∈ Set.range (g a)
  · have key := h a hη
    have hr : Set.range (D.idealSheaf.subschemeι ⁻¹ᵁ U a).ι =
        Set.range (pullback.snd (g a) D.idealSheaf.subschemeι) := by
      rw [Scheme.Opens.range_ι, Scheme.Pullback.range_snd, hrg]
      rfl
    have e1 : (D.idealSheaf.subschemeι ⁻¹ᵁ U a).ι ≫ D.idealSheaf.subschemeι ≫ S =
        (IsOpenImmersion.isoOfRangeEq _ _ hr).hom ≫
          (pullback.snd (g a) D.idealSheaf.subschemeι ≫ D.idealSheaf.subschemeι ≫ S) := by
      rw [← Category.assoc (IsOpenImmersion.isoOfRangeEq _ _ hr).hom,
        IsOpenImmersion.isoOfRangeEq_hom_fac]
    rw [e1]
    exact MorphismProperty.comp_mem _ _ _ inferInstance key
  · haveI : IsIntegral D.idealSheaf.subscheme := D.integral
    have hempty : ∀ z : D.idealSheaf.subscheme, D.idealSheaf.subschemeι z ∈ U a → False := by
      intro z hz
      apply hη
      rw [hrg]
      have hsp : D.genericPoint ⤳ D.idealSheaf.subschemeι z :=
        ((genericPoint_spec D.idealSheaf.subscheme).specializes (Set.mem_univ z)).map
          D.idealSheaf.subschemeι.continuous
      exact (U a).isOpen.stableUnderGeneralization hsp hz
    haveI : IsEmpty (D.idealSheaf.subschemeι ⁻¹ᵁ U a).toScheme := ⟨fun z => hempty z.1 z.2⟩
    exact smooth_of_isEmpty _

end Restriction

/-- The composite of the toric morphism of the identity with the structure morphism of the target
is the structure morphism of the source. -/
private theorem toricMorphism_id_comp_algebraMap {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ S : Set (𝕜 ⊗[ℤ] N)}
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) S σ) :
    toricMorphism ℂ 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) h ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p σ)))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p S)))) := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact Subtype.ext (AlgHom.commutes ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    (LinearMap.id : M →ₗ[ℤ] M).toAddMonoidHom).comp (supportedSubalgebra ℂ _).val) x)

private theorem isExposedFaceOf_self {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
    PointedCone.IsExposedFaceOf p σ σ :=
  ⟨0, by simp [PointedCone.mem_dual], by ext u; simp⟩

section ChartCase

open CategoryTheory.Limits

/-- The local statement on one chart: if the generic point of the prime divisor `D` lies in the
image of the open immersion `g` of the affine toric variety of a smooth cone, the restriction of
`D` to the image of `g` is smooth. -/
private theorem smooth_chart_case {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {S : Set (𝕜 ⊗[ℤ] N)}
    {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hτS : (τ : Set (𝕜 ⊗[ℤ] N)) = S)
    (hτr : PointedCone.IsRationalPolyhedral τ) (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hτsm : PointedCone.IsSmooth τ) {X' : Scheme.{0}}
    (π : X' ⟶ affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (g : affineToricVariety ℂ 𝕜 p S ⟶ X') [IsOpenImmersion g]
    (hmaps : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) S (σ : Set (𝕜 ⊗[ℤ] N)))
    (hgπ : g ≫ π = toricMorphism ℂ 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ ↦ rfl) hmaps)
    (htor : π.base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
      Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p S)).val.toRingHom) ≫ g).base)
    (D : PrimeDivisor X')
    (hD : Disjoint D.support (π.base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base))
    (hη : D.genericPoint ∈ Set.range g) :
    Smooth (pullback.snd g D.idealSheaf.subschemeι ≫ D.idealSheaf.subschemeι ≫ π ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) := by
  subst hτS
  obtain ⟨E, hE⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff g D).2 hη
  subst hE
  have hdisj : Disjoint (E.idealSheaf.support : Set (affineToricVariety ℂ 𝕜 p
      (τ : Set (𝕜 ⊗[ℤ] N)))) (Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) := by
    rw [Set.disjoint_left]
    rintro x hxE ⟨y, rfl⟩
    have hx : (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base y ∈
        closure {E.genericPoint} := by
      rw [← PrimeDivisor.support_eq_closure]; exact hxE
    have h1 := image_closure_subset_closure_image g.base.hom.continuous ⟨_, hx, rfl⟩
    rw [Set.image_singleton] at h1
    have h2 : g.base ((Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base y) ∈
        (OpenWeilRestriction.primeDivisorMap g E).support := by
      rw [PrimeDivisor.support_eq_closure, OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact h1
    refine Set.disjoint_left.1 hD h2 ?_
    rw [htor]
    exact ⟨y, rfl⟩
  obtain ⟨ρ, hρ, hEρ⟩ :=
    PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor
      (k := ℂ) p hτr hτs E hdisj
  refine smooth_pullback_snd_primeDivisorMap g E (π ≫ Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) ?_
  have hsm := smooth_primeDivisor_affineToricVariety p hτsm E hρ hEρ
  rw [← Category.assoc g π, hgπ, toricMorphism_id_comp_algebraMap]
  exact hsm

end ChartCase

/-- A smooth morphism is smooth in the sense of the smooth locus being everything. -/
private theorem isSmoothScheme_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : Smooth f) :
    Mori.IsSmoothScheme f := by
  refine eq_top_iff.2 (Mori.le_smoothLocus (f := f) (U := ⊤) ?_)
  exact MorphismProperty.comp_mem _ _ _ inferInstance hf

set_option maxHeartbeats 1600000 in
/-- **Boundary divisors of a smooth normalized blow-up are smooth.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a
salient rational polyhedral cone, `A ⊆ P_σ` finite and nonempty with every cone of the linearity
subdivision `Σ_A` smooth, and `π : X_{σ,A} ⟶ X_σ` the normalized blow-up along the monomial ideal
`I_A`. A prime divisor `D` of `X_{σ,A}` whose support misses `π⁻¹(ι_σ(T_N))` is smooth over `ℂ`. -/
@[mmp "lem_tsr_blow_snc_components_smooth"]
public theorem PointedCone.IsRationalPolyhedral.isSmoothScheme_primeDivisor_normalizedBlowUp
    {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hsmooth : ∀ τ ∈ linearitySubdivision 𝕜 p σ A hA, PointedCone.IsSmooth τ)
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (D : AlgebraicGeometry.PrimeDivisor
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))
    (hD : Disjoint D.support ((normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map
      (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    Mori.IsSmoothScheme (D.idealSheaf.subschemeι ≫ normalizedBlowUp _ hI ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) := by
  classical
  obtain ⟨U, ι, hcov, hπ, -, htor⟩ :=
    PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
      p hσ hσs A hA hAσ hI
  have hS : Smooth (D.idealSheaf.subschemeι ≫ normalizedBlowUp _ hI ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) := by
    refine smooth_primeDivisor_of_cover D _ U hcov _ (fun a => (ι a).hom ≫ (U a).ι)
      (fun a => range_iso_comp_opens_ι (ι a)) ?_
    intro a hη
    obtain ⟨τ, hτ, hτr, hτs⟩ :=
      PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA a.2
    have hτsm : PointedCone.IsSmooth τ :=
      hsmooth τ ⟨a, a.2, τ, hτ, isExposedFaceOf_self p τ⟩
    exact smooth_chart_case p hτ hτr hτs hτsm (σ := σ) (normalizedBlowUp _ hI)
      ((ι a).hom ≫ (U a).ι) (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)
      (by rw [Category.assoc]; exact hπ a) (htor a) D hD hη
  exact isSmoothScheme_of_smooth _ hS

end MMP

end
