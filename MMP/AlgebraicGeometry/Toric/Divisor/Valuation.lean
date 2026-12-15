module
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.MonomialValuation
public import MMP.AlgebraicGeometry.Toric.Divisor.IsPrimeDivisor
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationHom
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationSingle
public import MMP.AlgebraicGeometry.Toric.Divisor.LocalRing
public import MMP.AlgebraicGeometry.Toric.OrbitIdealPrime

/-!
# The valuation of a toric divisor

Let `N` be a lattice with dual lattice `M` and pairing `⟨·, ·⟩ : M × N → ℤ`, let `N_ℝ = ℝ ⊗ N`,
and let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone with dual cone `σ^∨`. Let `ℂ[M]` be
the group algebra of `M`, with basis the characters `χ^m` for `m ∈ M`, and let `ℂ[P_σ] ⊆ ℂ[M]` be
the subalgebra spanned by the characters `χ^m` with `m ∈ P_σ = σ^∨ ∩ M`, so that
`X_σ = Spec ℂ[P_σ]` is the affine toric variety of `σ`. Let `ρ ∈ σ(1)` be a ray of `σ`, that is, a
one-dimensional face of `σ`, with primitive generator `v_ρ ∈ N`, and let `𝔭_ρ ⊆ ℂ[P_σ]` be the
orbit ideal of `ρ`, spanned by the characters `χ^m` with `m ∈ P_σ` and `⟨m, v_ρ⟩ > 0`. The toric
divisor `D_ρ = V(𝔭_ρ)`, the closed subscheme of `X_σ` cut out by `𝔭_ρ`, is a prime divisor of
`X_σ` with generic point `𝔭_ρ`. Let `ν_ρ` be the monomial valuation on the function field `ℂ(M)`
of `X_σ`, the fraction field of `ℂ[M]`, given by `ν_ρ(χ^m) = ⟨m, v_ρ⟩` for `m ∈ M`. The normalized
valuation `v_{D_ρ}` of `D_ρ` on `ℂ(M)` is `ν_ρ`. The local ring of `X_σ` at `𝔭_ρ` is
`ℂ[P_σ]_{𝔭_ρ} = 𝒪_{ν_ρ}`, the valuation ring of `ν_ρ`, a discrete valuation ring with uniformizer
a character `χ^m` with `⟨m, v_ρ⟩ = 1`.

## Main results

* `PointedCone.IsRayOf.ord_eq_monomialValuation`: for a prime divisor `E` of `X_σ` whose ideal
  sheaf is `toricDivisor`, the ideal sheaf of `D_ρ`, and a nonzero rational function `φ` on `X_σ`
  with `φ · b = a`, where `a, b ∈ ℂ[P_σ]` and `b ≠ 0`, the order of vanishing `v_E(φ)` of `φ`
  along `E` is `ν_ρ(a / b)`.

## Implementation notes

The coefficient field `ℂ` is replaced by a domain `k`, and `ℝ` by a linearly ordered field `𝕜`, so
that `X_σ = Spec k[P_σ]` and `N_ℝ = 𝕜 ⊗[ℤ] N`; the lattice is encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank. A primitive generator of `ρ` is a lattice
vector `v : N` whose multiples `n • v` with `n : ℕ` are exactly the lattice points of `ρ`, and
which spans `ρ`: `ρ = PointedCone.hull 𝕜 {1 ⊗ₜ v}`. Strict convexity of `σ` is not assumed, since
the existence of a primitive generator of `ρ` implies that `σ` is strictly convex.

The prime divisor `D_ρ` is a prime divisor `E` of `X_σ` with
`E.idealSheaf = toricDivisor k 𝕜 p σ ρ`, and
`PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor` asserts that a prime divisor
of `X_σ` with ideal sheaf `toricDivisor k 𝕜 p σ ρ` exists. The normalized valuation of `E` is
`Mori.PrimeDivisor.ord`, which is defined on locally Noetherian normal schemes, so normality and
local Noetherianity of `X_σ` are instance arguments.

The function field `ℂ(M)` is any fraction field `K` of `k[M]`, on which `ν_ρ` is
`monomialValuation k p v`. The field `K(X_σ)` of rational functions of `X_σ` is
`Mori.RationalFunctions`. A rational function `φ ∈ K(X_σ)` is matched with an element of `K`
through a representation `φ · b = a` with `a, b ∈ k[P_σ]` and `b ≠ 0`, the elements of `k[P_σ]`
being viewed in `K(X_σ)` through the global sections `Γ(X_σ, 𝒪_{X_σ}) ≅ k[P_σ]` and the inclusion
`𝒪_{X_σ} ⟶ 𝒦_{X_σ}` of the structure sheaf into the sheaf of rational functions, and in `K`
through `k[P_σ] ⊆ k[M]`. Every unit `φ` of `K(X_σ)` satisfies `φ · b = a` for some
`a, b ∈ k[P_σ]` with `b ≠ 0`, and `φ` is matched with the element `a / b` of `K`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

open TensorProduct AlgebraicGeometry CategoryTheory Opposite

public section

namespace MMP

universe u

private lemma withTop_eq_zero_of_add {x y : WithTop ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 := by
  induction x using WithTop.recTopCoe with
  | top => simp at h
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top => simp at h
    | coe b =>
      norm_cast at hx hy h ⊢
      omega

private lemma valuation_one_eq_zero {K : Type*} [Field K] (w : K → WithTop ℤ)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y) : w 1 = 0 := by
  have h := hmul 1 1
  rw [mul_one] at h
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hne 1 one_ne_zero)
  rw [← ha] at h ⊢
  norm_cast at h ⊢
  omega

private lemma coe_eq_valuation_div {K : Type*} [Field K] (w : K → WithTop ℤ)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y) {A B : K} (hB : B ≠ 0)
    {ma mb o : ℤ} (hA : w A = ma) (hB' : w B = mb) (h : ma = o + mb) :
    (o : WithTop ℤ) = w (A / B) := by
  have hw1 := valuation_one_eq_zero w hne hmul
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hne _ (inv_ne_zero hB))
  have h1 := hmul B B⁻¹
  rw [mul_inv_cancel₀ hB, hw1, hB', ← hr] at h1
  rw [div_eq_mul_inv, hmul, hA, ← hr]
  have h2 : mb + r = 0 := by exact_mod_cast h1.symm
  norm_cast
  omega

private lemma moduleFree_of_isPerfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    Module.Free ℤ M :=
  Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm

private lemma isAddTorsionFree_of_moduleFree (M : Type*) [AddCommGroup M] [Module.Free ℤ M] :
    IsAddTorsionFree M := by
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private lemma uniqueSums_of_moduleFree (M : Type*) [AddCommGroup M] [Module.Free ℤ M] :
    UniqueSums M :=
  UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance

private lemma exists_apply_eq_one_of_isRayOf {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) : ∃ m₁ : M, p m₁ v = 1 := by
  obtain ⟨n, b, hb⟩ := PointedCone.IsRayOf.exists_basis_apply_zero_eq hρ ⟨hv, hρv⟩
  obtain ⟨m₁, hm₁⟩ := (LinearMap.IsPerfPair.bijective_left p).2 (b.coord 0)
  refine ⟨m₁, ?_⟩
  rw [hm₁, ← hb]
  simp

/-- Let `ι` embed a discrete valuation ring `R₀` in a field `K` with image the nonnegative part of
a `ℤ`-valued additive valuation `w` which takes the value `1`. Then every nonzero element of `R₀`
is a unit times a power of a uniformizer, the exponent being `w`. -/
private lemma exists_unit_mul_pow_of_valuation {R0 K : Type*} [CommRing R0] [IsDomain R0]
    [IsDiscreteValuationRing R0] [Field K] (ι : R0 →+* K)
    (w : K → WithTop ℤ) (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y)
    (hA : ∀ x : K, x ∈ Set.range ι ↔ 0 ≤ w x) {π : K} (hπ : w π = 1) {a : R0} (ha : a ≠ 0)
    (hι : Function.Injective ι) :
    ∃ (m : ℕ) (u ϖ : R0), IsUnit u ∧ Irreducible ϖ ∧ a = u * ϖ ^ m ∧ w (ι a) = m := by
  have hw1 := valuation_one_eq_zero w hne hmul
  have hπ0 : π ≠ 0 := by
    intro h
    have h2 := hmul 0 0
    rw [mul_zero] at h2
    rw [h] at hπ
    rw [hπ] at h2
    norm_cast at h2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R0
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hne _ ((map_ne_zero_iff ι hι).2 hϖ0))
  have hr0 : 0 ≤ r := by
    have := (hA _).1 ⟨ϖ, rfl⟩
    rw [← hr] at this
    exact_mod_cast this
  have hpow : ∀ n : ℕ, w (ι ϖ ^ n) = ((n * r : ℤ) : WithTop ℤ) := by
    intro n
    induction n with
    | zero => simp [hw1]
    | succ n ih =>
      rw [pow_succ, hmul, ih, ← hr, ← WithTop.coe_add]
      congr 1
      push_cast
      ring
  have hunit : ∀ u : R0, IsUnit u → w (ι u) = 0 := by
    intro u hu
    obtain ⟨u, rfl⟩ := hu
    have h1 : 0 ≤ w (ι (u : R0)) := (hA _).1 ⟨_, rfl⟩
    have h2 : 0 ≤ w (ι ((u⁻¹ : R0ˣ) : R0)) := (hA _).1 ⟨_, rfl⟩
    have h3 := hmul (ι (u : R0)) (ι ((u⁻¹ : R0ˣ) : R0))
    rw [← map_mul, Units.mul_inv, map_one, hw1] at h3
    exact withTop_eq_zero_of_add h1 h2 h3.symm
  have key : ∀ y : R0, y ≠ 0 → ∃ (n : ℕ) (u : R0), IsUnit u ∧ y = u * ϖ ^ n ∧
      w (ι y) = ((n * r : ℤ) : WithTop ℤ) := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hϖ
    refine ⟨n, u, u.isUnit, hu, ?_⟩
    rw [hu, map_mul, hmul, hunit _ u.isUnit, map_pow, hpow, zero_add]
  obtain ⟨t, ht⟩ := (hA π).2 (by rw [hπ]; exact zero_le_one)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hπ0 (by rw [← ht, map_zero])
  obtain ⟨j, -, -, -, hj⟩ := key t ht0
  rw [ht, hπ] at hj
  have hj' : (j : ℤ) * r = 1 := by exact_mod_cast hj.symm
  have hr1 : r = 1 := Int.eq_one_of_mul_eq_one_left hr0 hj'
  obtain ⟨n, u, hu, hy, hw⟩ := key a ha
  refine ⟨n, u, ϖ, hu, hϖ, hy, ?_⟩
  rw [hw, hr1]
  simp

/-- The support of a prime divisor is the closure of its generic point. -/
private theorem coe_support_eq_closure {X : Scheme.{u}} (E : PrimeDivisor X) :
    (E.idealSheaf.support : Set X) = closure {E.genericPoint} := by
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  have hc : IsClosed (Set.range E.idealSheaf.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact E.idealSheaf.support.isClosed
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have : genericPoint E.idealSheaf.subscheme ⤳ y :=
      (genericPoint_spec _).specializes (Set.mem_univ _)
    exact (specializes_iff_mem_closure).1 (this.map E.idealSheaf.subschemeι.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.2 ⟨genericPoint _, rfl⟩) hc

/-- A prime divisor whose ideal sheaf is the toric divisor of a ray has the orbit ideal as generic
point. -/
private lemma genericPoint_eq_orbitIdeal (k : Type*) [CommRing k] (𝕜 : Type*) {M N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hE : E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)))
    (hprime : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).IsPrime) :
    E.genericPoint = (⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ :
      PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) := by
  have h1 := congrArg (fun I : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData =>
    (I.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) hE
  simp only [toricDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
  rw [coe_support_eq_closure E] at h1
  refine (inseparable_iff_closure_eq.2 ?_).eq
  rw [h1]
  exact (PrimeSpectrum.closure_singleton
    (⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ :
      PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).symm

/-- The localization of `k[P_σ]` at the orbit ideal of a ray embeds in a fraction field `K` of
`k[M]` as the valuation ring of the monomial valuation. -/
private lemma exists_ringHom_localization
    {k : Type*} [CommRing k] [IsDomain k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    (K : Type*) [Field K] [Algebra (AddMonoidAlgebra k M) K]
    [IsFractionRing (AddMonoidAlgebra k M) K]
    (𝔮 : Ideal (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) [𝔮.IsPrime]
    (h𝔮 : 𝔮 = orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))) :
    ∃ ι : Localization.AtPrime 𝔮 →+* K, Function.Injective ι ∧
      (∀ c : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        ι (algebraMap _ _ c) = algebraMap (AddMonoidAlgebra k M) K (c : AddMonoidAlgebra k M)) ∧
      ∀ x : K, x ∈ Set.range ι ↔ 0 ≤ monomialValuation k p v x := by
  classical
  subst h𝔮
  haveI := moduleFree_of_isPerfPair p
  haveI := isAddTorsionFree_of_moduleFree M
  haveI := uniqueSums_of_moduleFree M
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  have hS : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl ≤
      nonZeroDivisors (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    Ideal.primeCompl_le_nonZeroDivisors _
  let g : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) →+* K :=
    algebraMap _ K
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (AddMonoidAlgebra k M) K).comp Subtype.val_injective
  have hg : ∀ y : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl,
      IsUnit (g y) := by
    intro y
    have hy : (y : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) ≠ 0 :=
      nonZeroDivisors.ne_zero (hS y.2)
    exact (map_ne_zero_iff g hginj |>.2 hy).isUnit
  refine ⟨IsLocalization.lift hg, ?_, fun c => IsLocalization.lift_eq hg c, ?_⟩
  · rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [(IsLocalization.injective (Localization.AtPrime _) hS).eq_iff, hginj.eq_iff]
  · intro x
    refine Iff.trans ?_ (Set.ext_iff.1
      (PointedCone.IsRayOf.localization_eq_setOf_monomialValuation_nonneg p hσ hρ hv hρv k K) x)
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj
        (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl z
      refine ⟨a, s, s.2, ?_⟩
      have h1 := congrArg (IsLocalization.lift hg) hz
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      have h2 : g (s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) ≠ 0 :=
        (hg s).ne_zero
      change _ = g a * (g s)⁻¹
      rw [← h1]
      field_simp
    · rintro ⟨a, s, hs, rfl⟩
      let s' : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl := ⟨s, hs⟩
      refine ⟨IsLocalization.mk' (Localization.AtPrime _) a s', ?_⟩
      have h1 := IsLocalization.mk'_spec (Localization.AtPrime
        (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)))) a s'
      have h1' := congrArg (IsLocalization.lift hg) h1
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1'
      have h2 : g s ≠ 0 := (hg s').ne_zero
      change _ = g a * (g s)⁻¹
      rw [← h1']
      field_simp
      rfl

/-- The normalized valuation of a prime divisor `E` of `Spec R` at the germ at `E` of a section
`ΓSpecIso⁻¹ c`, for `c ∈ R`. -/
private noncomputable def germValuation {R : Type u} [CommRing R]
    [IsNormal (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (E : Mori.PrimeDivisor (Spec (CommRingCat.of R))) (c : R) :
    WithZero (Multiplicative ℤ) :=
  E.valuation (E.toComponent.hom
    ((Spec (CommRingCat.of R)).presheaf.germ ⊤ E.genericPoint trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)))

/-- Let `E` be a prime divisor of `Spec R` whose local ring `𝒪_{X,E}` is embedded in a field `K`
by a map `ι` out of `R_𝔭`, with image the nonnegative part of a valuation `w` taking the value `1`.
Then the normalized valuation of `E` on the germ at `E` of a nonzero `c ∈ R` is `w c`. -/
private lemma valuation_germ_eq {R : Type u} [CommRing R]
    [IsNormal (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (E : Mori.PrimeDivisor (Spec (CommRingCat.of R))) {K : Type*} [Field K]
    (g : R →+* K) (hg : Function.Injective g)
    (w : K → WithTop ℤ) (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y)
    {π : K} (hπ : w π = 1)
    (ι : Localization.AtPrime (show PrimeSpectrum R from E.genericPoint).asIdeal →+* K)
    (hιinj : Function.Injective ι)
    (hιc : ∀ c : R, ι (algebraMap R _ c) = g c)
    (hιr : ∀ y : K, y ∈ Set.range ι ↔ 0 ≤ w y) (c : R) (hc : c ≠ 0) :
    ∃ m : ℤ, w (g c) = (m : WithTop ℤ) ∧ germValuation E c = WithZero.exp m := by
  unfold germValuation
  let x : PrimeSpectrum R := E.genericPoint
  let e := Spec.stalkIso (CommRingCat.of R) x
  let eq : E.localRing ≃+* Localization.AtPrime x.asIdeal := e.commRingCatIsoToRingEquiv
  let ιE : E.localRing →+* K := ι.comp eq.toRingHom
  have hιEinj : Function.Injective ιE := hιinj.comp eq.injective
  have hιEr : ∀ y : K, y ∈ Set.range ιE ↔ 0 ≤ w y := by
    intro y
    rw [← hιr y]
    change y ∈ Set.range (ι ∘ eq) ↔ _
    rw [Function.Surjective.range_comp eq.surjective]
  haveI : IsDiscreteValuationRing E.localRing := E.isDiscreteValuationRing_localRing
  set γ := (Spec (CommRingCat.of R)).presheaf.germ ⊤ E.genericPoint trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) with hγ
  have hge : eq γ = algebraMap R (Localization.AtPrime x.asIdeal) c := by
    have h := ConcreteCategory.congr_hom (Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) x)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) = c := by
      simp
    rw [h2] at h
    exact h
  have hγι : ιE γ = g c := by
    change ι (eq γ) = _
    rw [hge, hιc]
  have hγ0 : γ ≠ 0 := fun h => (map_ne_zero_iff g hg |>.2 hc) (by rw [← hγι, h, map_zero])
  obtain ⟨m, u, ϖ, hu, hϖ, hγeq, hw⟩ :=
    exists_unit_mul_pow_of_valuation ιE w hne hmul hιEr hπ hγ0 hιEinj
  refine ⟨m, by rw [← hγι]; exact hw, ?_⟩
  rw [hγeq, map_mul, map_mul, map_pow, map_pow, E.valuation_toComponent_of_isUnit hu,
    E.valuation_toComponent_of_irreducible hϖ, one_mul, ← WithZero.exp_nsmul]
  congr 1
  simp

private lemma germValuation_zero {R : Type u} [CommRing R]
    [IsNormal (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (E : Mori.PrimeDivisor (Spec (CommRingCat.of R))) : germValuation E (0 : R) = 0 := by
  unfold germValuation
  rw [RingHom.map_zero, RingHom.map_zero, RingHom.map_zero, map_zero]

/-- If `φ · b = a` in the rational functions of `Spec R`, then `v_E(a) = v_E(φ) v_E(b)`. -/
private lemma germValuation_eq_exp_ord_mul {R : Type u} [CommRing R]
    [IsNormal (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (E : Mori.PrimeDivisor (Spec (CommRingCat.of R))) (a b : R)
    (φ : (Mori.RationalFunctions (Spec (CommRingCat.of R)))ˣ)
    (hφ : (φ : Mori.RationalFunctions (Spec (CommRingCat.of R))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom b)) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a))) :
    germValuation E a = WithZero.exp (E.ord φ) * germValuation E b := by
  have hcomp : ∀ c : R,
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) E.component =
        E.toComponent.hom
          ((Spec (CommRingCat.of R)).presheaf.germ ⊤ E.genericPoint trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) := fun c =>
    (TopCat.Presheaf.germ_stalkSpecializes_apply
      (Spec (CommRingCat.of R)).presheaf (U := ⊤)
      (y := E.genericPoint) trivial E.specializes_genericPoint
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)).symm
  have hφZ := congrFun hφ E.component
  rw [Pi.mul_apply, hcomp, hcomp] at hφZ
  unfold germValuation
  rw [← hφZ, map_mul, E.valuation_component φ]

/-- **The valuation of a toric divisor.** Let `ρ` be a ray of a rational polyhedral cone
`σ ⊆ 𝕜 ⊗[ℤ] N`, with primitive generator `v ∈ N`, and let `E` be the prime divisor `D_ρ` of the
affine toric variety `X_σ`. For a unit `φ` of the rational functions of `X_σ` with `φ · b = a`,
where `a, b ∈ k[P_σ]` and `b ≠ 0`, the order of vanishing of `φ` along `E` is the monomial
valuation `ν_ρ(a / b)` of `a / b` in a fraction field `K` of `k[M]`: `v_{D_ρ} = ν_ρ`. -/
@[mmp "lem_tsr_toric_divisor_valuation"]
public theorem PointedCone.IsRayOf.ord_eq_monomialValuation
    {k : Type*} [CommRing k] [IsDomain k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    [IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hE : E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)))
    (K : Type*) [Field K] [Algebra (AddMonoidAlgebra k M) K]
    [IsFractionRing (AddMonoidAlgebra k M) K]
    (a b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) (hb : b ≠ 0)
    (φ : (Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))ˣ)
    (hφ : (φ : Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b)) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))) :
    ((E.ord φ : ℤ) : WithTop ℤ) =
      monomialValuation k p v (algebraMap (AddMonoidAlgebra k M) K (a : AddMonoidAlgebra k M) /
        algebraMap (AddMonoidAlgebra k M) K (b : AddMonoidAlgebra k M)) := by
  classical
  haveI := moduleFree_of_isPerfPair p
  haveI := isAddTorsionFree_of_moduleFree M
  haveI := uniqueSums_of_moduleFree M
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI hprime := isPrime_orbitIdeal k 𝕜 p hF
  have hgen := genericPoint_eq_orbitIdeal k 𝕜 p E hE hprime
  obtain ⟨m₁, hm₁⟩ := exists_apply_eq_one_of_isRayOf p hρ hv hρv
  have hπ : monomialValuation k p v (algebraMap (AddMonoidAlgebra k M) K
      (AddMonoidAlgebra.single m₁ (1 : k))) = 1 := by
    rw [monomialValuation_single k p v (one_mem _) m₁, hm₁]
    simp
  have hval := monomialValuation_ne_top_and_mul (K := K) k p v
  set x : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    E.genericPoint with hx
  haveI : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨ι, hιinj, hιc, hιr⟩ := exists_ringHom_localization p hσ hρ hv hρv K x.asIdeal
    (congrArg PrimeSpectrum.asIdeal hgen)
  let g : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) →+* K :=
    (algebraMap (AddMonoidAlgebra k M) K).comp
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (AddMonoidAlgebra k M) K).comp Subtype.val_injective
  have key := fun c hc => valuation_germ_eq E g hginj (monomialValuation k p v) hval.1 hval.2 hπ
    ι hιinj hιc hιr c hc
  have hφ' := germValuation_eq_exp_ord_mul E a b φ hφ
  obtain ⟨mb, hwb, hvb⟩ := key b hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [germValuation_zero, hvb] at hφ'
    exact mul_ne_zero WithZero.exp_ne_zero WithZero.exp_ne_zero hφ'.symm
  obtain ⟨ma, hwa, hvaa⟩ := key a ha0
  rw [hvaa, hvb, ← WithZero.exp_add] at hφ'
  have hB0 : algebraMap (AddMonoidAlgebra k M) K (b : AddMonoidAlgebra k M) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (AddMonoidAlgebra k M) K)).2
      fun h => hb (Subtype.ext h)
  exact coe_eq_valuation_div (monomialValuation k p v) hval.1 hval.2 hB0 hwa hwb
    (WithZero.exp_injective hφ')

end MMP

end
