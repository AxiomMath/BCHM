module
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeContainsToricDivisor
public import MMP.AlgebraicGeometry.Toric.Divisor.Valuation
public import MMP.AlgebraicGeometry.Toric.Divisor.Distinct

/-!
# The divisor of a character on an affine toric variety

Let `N` be a free `ℤ`-module of finite rank and `M` its dual lattice, given by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, written `⟨m, v⟩ = p m v`. Let `k` be a domain, `𝕜` a linearly ordered
field, and `σ` a salient rational polyhedral cone in `N_𝕜 = 𝕜 ⊗[ℤ] N`, with dual cone
`σ^∨ ⊆ M_𝕜 = 𝕜 ⊗[ℤ] M`. For `m ∈ M` write `χ^m` for the monomial of `m` in the group algebra
`k[M]`. Let `P_σ = σ^∨ ∩ M` and let `X_σ = Spec k[P_σ]` be the affine toric variety of `σ`; it
contains the torus `T_N = Spec k[M]` as an open subscheme, so each `χ^m` is a rational function on
`X_σ`. For a ray `ρ` of `σ` let `v_ρ ∈ N` be its primitive generator, and let the toric divisor
`D_ρ ⊆ X_σ` be the prime divisor cut out by the ideal of `k[P_σ]` spanned by the `χ^m` with
`m ∈ P_σ` and `⟨m, v_ρ⟩ > 0`. The principal divisor of `χ^m` is `div(χ^m) = ∑_ρ ⟨m, v_ρ⟩ D_ρ`,
the sum running over the rays `ρ` of `σ`.

## Main results

* `MMP.PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character`: the coefficient of
  `div(χ^m)` at a prime divisor `E` of `X_σ` is the sum of `⟨m, v_ρ⟩` over the rays `ρ` of `σ`
  with `D_ρ = E`.

## Implementation notes

The equality of divisors is stated coefficientwise: for every prime divisor `E`, the coefficient
of `∑_ρ ⟨m, v_ρ⟩ D_ρ` at `E` is the sum of `⟨m, v_ρ⟩` over the rays `ρ` whose toric divisor
`D_ρ`, as an ideal sheaf, is the ideal sheaf of `E`. The primitive generator `v_ρ` is recorded by
its defining property: the lattice points of `ρ` are the natural multiples of `v_ρ`, and `v_ρ`
spans `ρ` as a cone. The sum therefore runs over pairs `(ρ, v_ρ)`.

The scheme `X_σ` is `MMP.affineToricVariety k 𝕜 p σ`, the divisor `D_ρ` is
`MMP.toricDivisor k 𝕜 p σ ρ`, and `K(X_σ)` is `MMP.Mori.RationalFunctions` of `X_σ`. The
character `χ^m` is a unit `φ` of `K(X_σ)` characterized by `φ · b = a` for elements `a, b` of
`k[P_σ]` with `b ≠ 0` and `a = χ^m b` in `k[M]`; such `a, b` exist since `P_σ` generates `M` as a
group, and they determine `φ`. Elements of `k[P_σ]` are viewed in `K(X_σ)` through the global
sections of the affine scheme `X_σ` and the map from the structure sheaf to the sheaf of rational
functions.

Principal divisors are defined only on Noetherian normal schemes, so the normality and local
Noetherianity of `X_σ` are taken as instance arguments; both hold for the affine toric variety of
a cone over a field.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics 124, American Mathematical Society, 2011
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993
-/

open TensorProduct AlgebraicGeometry CategoryTheory Opposite

public section

namespace MMP

universe u

private theorem closureSingleton_lt' {R : Type*} [CommRing R] {x y : PrimeSpectrum R} (h : x < y) :
    TopologicalSpace.IrreducibleCloseds.closureSingleton y <
      TopologicalSpace.IrreducibleCloseds.closureSingleton x := by
  refine lt_of_le_of_ne ?_ ?_
  · exact specializes_iff_closure_subset.1 ((PrimeSpectrum.le_iff_specializes _ _).1 h.le)
  · intro heq
    have h1 : closure {y} = closure {x} :=
      congrArg (fun Z : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) =>
        (Z : Set (PrimeSpectrum R))) heq
    have h2 : y ⤳ x := specializes_iff_closure_subset.2 (h1 ▸ subset_rfl)
    exact h.not_ge ((PrimeSpectrum.le_iff_specializes _ _).2 h2)

/-- An ideal sheaf with reduced subscheme equals its radical. -/
private theorem idealSheaf_eq_radical' {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : I = I.radical := by
  refine le_antisymm I.le_radical ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have : IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := inferInstance
  exact IsNilpotent.eq_zero ⟨n, by rwa [← map_pow]⟩

/-- The support of a prime divisor is the closure of its generic point. -/
private theorem coe_support_eq_closure' {X : Scheme.{u}} (E : PrimeDivisor X) :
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

private theorem isAddTorsionFree_of_isPerfPair' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    IsAddTorsionFree M := by
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private theorem isDomain_supportedSubalgebra_of_isPerfPair' (k : Type*) {M N : Type*} [CommRing k]
    [IsDomain k] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (P : AddSubmonoid M) :
    IsDomain (supportedSubalgebra k P) := by
  classical
  let b := Module.Free.chooseBasis ℤ (N →ₗ[ℤ] ℤ)
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((b.repr.toLinearMap ∘ₗ p).toAddMonoidHom.toAddHom)
    (b.repr.injective.comp (LinearMap.IsPerfPair.bijective_left p).1) inferInstance
  infer_instance

/-- **Prime divisors outside the torus are toric divisors**, in arbitrary universes. -/
private theorem exists_isRayOf_idealSheaf_eq_toricDivisor_aux
    {k : Type*} [CommRing k] [IsDomain k] {𝕜 : Type*} {M : Type*} {N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hE : Disjoint (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
  classical
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair' p
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra_of_isPerfPair' k p _
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hrange := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
      (k := k) p hσ hσs hm₀ hray).2
  set χ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.of' k M m₀, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₀)⟩ with hχ
  haveI : AlgebraicGeometry.IsIntegral E.idealSheaf.subscheme := E.integral
  have hsupp := coe_support_eq_closure' E
  set q : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    E.genericPoint with hq
  have hqmem : E.genericPoint ∈
      (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
    rw [hsupp]; exact subset_closure rfl
  have hχq : χ ∈ q.asIdeal := by
    have h1 := Set.disjoint_left.1 hE hqmem
    rw [hrange] at h1
    by_contra hc
    exact h1 ((PrimeSpectrum.mem_basicOpen χ q).2 hc)
  haveI : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨ρ, hρ, hle⟩ := PointedCone.IsRationalPolyhedral.exists_isRayOf_orbitIdeal_le
    (k := k) p hσ hσs (q := q.asIdeal) ⟨χ, hχq, rfl⟩
  refine ⟨ρ, hρ, ?_⟩
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI hprime := isPrime_orbitIdeal k 𝕜 p hF
  set P : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    ⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ with hP
  have hPq : P ≤ q := hle
  have hχne : χ ≠ 0 := by
    intro h
    have := congrArg (fun x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) =>
      (x : AddMonoidAlgebra k M)) h
    simp [hχ, AddMonoidAlgebra.of'_apply] at this
  have hχP : χ ∈ P.asIdeal := by
    obtain ⟨v, hv1, hv2⟩ := (PointedCone.IsRayOf.existsUnique_primitive_generator
      (p := p) hσ hσs hρ).exists
    have h1 := hray ρ v hρ hv1 hv2
    refine Ideal.subset_span ⟨m₀, ⟨hm₀, (1 : 𝕜) ⊗ₜ[ℤ] v, ?_, ?_⟩, rfl⟩
    · rw [hv2]; exact Submodule.subset_span rfl
    · have : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] m₀) =
          ((p m₀ v : ℤ) : 𝕜) := by simp
      rw [this]
      have : (0 : ℤ) < p m₀ v := by omega
      exact_mod_cast this.ne'
  set B : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    ⟨⊥, inferInstance⟩ with hB
  have hbotP : B < P := by
    refine lt_of_le_of_ne (fun x _ => by simp [hB] at *; simp_all) ?_
    intro h
    have h2 : χ ∈ P.asIdeal := hχP
    rw [← h] at h2
    exact hχne h2
  have hqP : q = P := by
    by_contra hne
    have hlt : P < q := lt_of_le_of_ne hPq (Ne.symm hne)
    have h3 := Order.coheight_add_one_le (closureSingleton_lt' hlt)
    have h4 := Order.coheight_add_one_le (closureSingleton_lt' hbotP)
    have h5 := E.codimension_closureSingleton_genericPoint
    unfold codimension at h5
    have h7 : Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton q) = 1 := h5
    rw [h7] at h3
    have h8 : (2 : ℕ∞) ≤ 1 := calc
      (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton B) + 1 + 1 := by
        gcongr
        exact zero_le
      _ ≤ Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton P) + 1 := by
        gcongr
      _ ≤ 1 := h3
    exact absurd h8 (by norm_num)
  have hI : E.idealSheaf = E.idealSheaf.radical := idealSheaf_eq_radical' E.idealSheaf
  rw [hI, ← Scheme.IdealSheafData.vanishingIdeal_support]
  unfold toricDivisor
  congr 1
  apply TopologicalSpace.Closeds.ext
  show (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
    PrimeSpectrum.zeroLocus
    (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) :
      Set (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))
  rw [hsupp]
  have : closure ({E.genericPoint} : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
      closure ({P} : Set (PrimeSpectrum
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) := by
    rw [show E.genericPoint = P from hqP]
    rfl
  rw [this, PrimeSpectrum.closure_singleton]

private lemma mem_supported_of_single' {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {q : M} (hq : q ∈ P) (c : k) :
    (AddMonoidAlgebra.single q c) ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

/-- Every lattice point is the difference of a point of `P_σ` and a multiple of an interior
point `m₀`. -/
private lemma exists_eq_sub_nsmul {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m₀ : M} (hm₀ : m₀ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v) (x : M) :
    ∃ q ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)), ∃ n : ℕ, x = q - n • m₀ := by
  classical
  have key : ∀ (l : N) (x : M), pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p x l : ℤ) : 𝕜) := by
    intro l x
    simp
  have hmem : ∀ x : M, ∀ T : Set (𝕜 ⊗[ℤ] N), x ∈ toricMonoid 𝕜 p T ↔
      ∀ u ∈ T, 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] x) := fun _ _ => Iff.rfl
  have hker : ∀ u ∈ (σ : Set (𝕜 ⊗[ℤ] N)),
      pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 → u = 0 := by
    intro u hu h0
    have e := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
    have hu' : u ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) := by
      rw [← e]; exact hu
    have := Submodule.span_induction
      (p := fun u _ => 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) ∧
        (pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 → u = 0)) ?_ ?_ ?_ ?_ hu'
    · exact this.2 h0
    · rintro _ ⟨v, ⟨ρ, hρ1, hρ2, hρ3⟩, rfl⟩
      have h1 := hray ρ v hρ1 hρ2 hρ3
      rw [key]
      have h2 : (1 : 𝕜) ≤ ((p m₀ v : ℤ) : 𝕜) := by exact_mod_cast h1
      refine ⟨by linarith, fun h => by linarith⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.add_apply]
      refine ⟨add_nonneg ha.1 hb.1, fun h => ?_⟩
      have h1 : pairingBaseChange 𝕜 p.flip a ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 := by linarith [ha.1, hb.1]
      have h2 : pairingBaseChange 𝕜 p.flip b ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 := by linarith [ha.1, hb.1]
      rw [ha.2 h1, hb.2 h2, add_zero]
    · rintro ⟨c, hc⟩ y _ hy
      show 0 ≤ pairingBaseChange 𝕜 p.flip (c • y) _ ∧ (pairingBaseChange 𝕜 p.flip (c • y) _ = 0 →
        (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • y = 0)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hc hy.1, fun h => ?_⟩
      rcases mul_eq_zero.1 h with hc0 | hy0
      · have : (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) = 0 := Subtype.ext hc0
        rw [this, zero_smul]
      · rw [hy.2 hy0]; simp
  have hx : x ∈ toricMonoid 𝕜 p ((σ : Set (𝕜 ⊗[ℤ] N)) ∩
      {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0}) := by
    rw [hmem]
    rintro u ⟨hu, hu0⟩
    rw [hker u hu hu0]
    simp
  have e := PointedCone.IsRationalPolyhedral.toricMonoid_inter_ker_eq p hσ hm₀
  have hx' : x ∈ ((toricMonoid 𝕜 p ((σ : Set (𝕜 ⊗[ℤ] N)) ∩
      {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0}) : AddSubmonoid M) : Set M) := hx
  rw [e] at hx'
  obtain ⟨q, hq, n, hn⟩ := hx'
  exact ⟨q, hq, n, hn⟩

/-- If `a = χ^m b` in `k[M]` and `χ^{m₀}` lies outside a prime `I` of `k[P]`, where every
lattice point is a difference of a point of `P` and a multiple of `m₀`, then there are
`c, s ∈ k[P]` outside `I` with `c b = s a`. -/
private lemma exists_mul_eq_of_not_mem {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {m₀ : M} (hm₀ : m₀ ∈ P)
    (hall : ∀ x : M, ∃ q ∈ P, ∃ n : ℕ, x = q - n • m₀) (m : M)
    (a b : supportedSubalgebra k P)
    (hab : (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m * b)
    (I : Ideal (supportedSubalgebra k P)) [hI : I.IsPrime]
    (hχ : (⟨AddMonoidAlgebra.single m₀ 1, mem_supported_of_single' P hm₀ 1⟩ :
      supportedSubalgebra k P) ∉ I) :
    ∃ c s : supportedSubalgebra k P, s ∉ I ∧ c ∉ I ∧ c * b = s * a := by
  classical
  let mkR : ∀ q ∈ P, supportedSubalgebra k P :=
    fun q hq => ⟨AddMonoidAlgebra.single q 1, mem_supported_of_single' P hq 1⟩
  have hpowmem : ∀ n : ℕ, n • m₀ ∈ P := fun n => P.nsmul_mem hm₀ n
  have hmkpow : ∀ n : ℕ, mkR (n • m₀) (hpowmem n) =
      (⟨AddMonoidAlgebra.single m₀ 1, mem_supported_of_single' P hm₀ 1⟩ :
        supportedSubalgebra k P) ^ n := by
    intro n
    apply Subtype.ext
    simp only [mkR, Subalgebra.coe_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hnot : ∀ n : ℕ, mkR (n • m₀) (hpowmem n) ∉ I := by
    intro n hmem
    rw [hmkpow] at hmem
    exact hχ (hI.mem_of_pow_mem n hmem)
  obtain ⟨q, hq, n, hn⟩ := hall m
  obtain ⟨q', hq', n', hn'⟩ := hall (-m)
  have hqm : q = m + n • m₀ := eq_add_of_sub_eq hn.symm
  have hqm' : q' = -m + n' • m₀ := eq_add_of_sub_eq hn'.symm
  have hcb : mkR q hq * b = mkR (n • m₀) (hpowmem n) * a := by
    apply Subtype.ext
    simp only [mkR, Subalgebra.coe_mul]
    rw [hab, AddMonoidAlgebra.of'_apply, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      mul_one, hqm, add_comm]
  have hcc : mkR q hq * mkR q' hq' =
      mkR (n • m₀) (hpowmem n) * mkR (n' • m₀) (hpowmem n') := by
    apply Subtype.ext
    simp only [mkR, Subalgebra.coe_mul]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one]
    rw [hqm, hqm']
    congr 1
    abel
  have hc : mkR q hq ∉ I := by
    intro hmem
    refine hI.mul_notMem (hnot n) (hnot n') ?_
    rw [← hcc]
    exact I.mul_mem_right _ hmem
  exact ⟨mkR q hq, mkR (n • m₀) (hpowmem n), hnot n, hc, hcb⟩

/-- If `φ · b = a` on `Spec R` and `c b = s a` with `c, s` outside the generic point of `E`, then
`φ` is a unit near `E`, so its order along `E` vanishes. -/
private lemma ord_eq_zero_of_mul_eq {R : Type u} [CommRing R] [IsDomain R]
    [IsNormal (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (E : Mori.PrimeDivisor (Spec (CommRingCat.of R))) (a b c s : R) (hb : b ≠ 0)
    (hs : s ∉ (show PrimeSpectrum R from E.genericPoint).asIdeal)
    (hc : c ∉ (show PrimeSpectrum R from E.genericPoint).asIdeal) (hcb : c * b = s * a)
    (φ : (Mori.RationalFunctions (Spec (CommRingCat.of R)))ˣ)
    (hφ : (φ : Mori.RationalFunctions (Spec (CommRingCat.of R))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom b)) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a))) :
    E.ord φ = 0 := by
  let x : PrimeSpectrum R := E.genericPoint
  haveI : x.asIdeal.IsPrime := x.isPrime
  let e := Spec.stalkIso (CommRingCat.of R) x
  let eq : E.localRing ≃+* Localization.AtPrime x.asIdeal := e.commRingCatIsoToRingEquiv
  have hge : ∀ c : R, eq ((Spec (CommRingCat.of R)).presheaf.germ ⊤ E.genericPoint trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) =
        algebraMap R (Localization.AtPrime x.asIdeal) c := by
    intro c
    have h := ConcreteCategory.congr_hom (Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) x)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) = c := by
      simp
    rw [h2] at h
    exact h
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
  set γ : R → E.localRing := fun c => (Spec (CommRingCat.of R)).presheaf.germ ⊤ E.genericPoint
    trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) with hγ
  let sP : x.asIdeal.primeCompl := ⟨s, hs⟩
  let U : Localization.AtPrime x.asIdeal :=
    IsLocalization.mk' (Localization.AtPrime x.asIdeal) c sP
  have hU : IsUnit U := (IsLocalization.AtPrime.isUnit_mk'_iff _ x.asIdeal c sP).2 hc
  have hsu : IsUnit (algebraMap R (Localization.AtPrime x.asIdeal) s) :=
    IsLocalization.map_units _ sP
  have hUb : U * algebraMap R (Localization.AtPrime x.asIdeal) b =
      algebraMap R (Localization.AtPrime x.asIdeal) a := by
    refine (hsu.mul_left_inj).1 ?_
    have h1 := IsLocalization.mk'_spec (Localization.AtPrime x.asIdeal) c sP
    calc U * algebraMap R (Localization.AtPrime x.asIdeal) b *
          algebraMap R (Localization.AtPrime x.asIdeal) s
        = (U * algebraMap R (Localization.AtPrime x.asIdeal) s) *
          algebraMap R (Localization.AtPrime x.asIdeal) b := by ring
      _ = algebraMap R (Localization.AtPrime x.asIdeal) (c * b) := by
        rw [map_mul]; congr 1
      _ = algebraMap R (Localization.AtPrime x.asIdeal) (s * a) := by rw [hcb]
      _ = _ := by rw [map_mul]; ring
  have hγa : γ a = eq.symm U * γ b := by
    apply eq.injective
    rw [map_mul, RingEquiv.apply_symm_apply]
    exact (hge a).trans (hUb.symm.trans (by rw [hge b]))
  have hbne : γ b ≠ 0 := by
    intro h0
    have h1 : eq (γ b) = algebraMap R (Localization.AtPrime x.asIdeal) b := hge b
    rw [h0, map_zero] at h1
    exact hb (IsLocalization.injective (Localization.AtPrime x.asIdeal)
      (Ideal.primeCompl_le_nonZeroDivisors x.asIdeal) (by rw [← h1, map_zero]))
  have hinj := Mori.stalkToRationalFunctions_injective (X := Spec (CommRingCat.of R))
    E.genericPoint_mem_component
  have hne : E.toComponent.hom (γ b) ≠ 0 := by
    intro h0
    exact hbne (hinj (by rw [h0, map_zero]))
  haveI := (Mori.RationalFunctions.isField_stalk (X := Spec (CommRingCat.of R))
    E.component).isDomain
  have hφZ := congrFun hφ E.component
  rw [Pi.mul_apply, hcomp, hcomp] at hφZ
  have hφ' : E.toComponent.hom (eq.symm U) =
      (φ : Mori.RationalFunctions (Spec (CommRingCat.of R))) E.component := by
    refine mul_right_cancel₀ hne ?_
    rw [hφZ]
    change _ = E.toComponent.hom (γ a)
    rw [hγa, map_mul]
  exact E.ord_eq_zero_of_isUnit (hU.map eq.symm) hφ'

/-- A prime divisor meeting the torus has order `0` along a character. -/
private lemma ord_eq_zero_of_not_disjoint
    {k : Type*} [CommRing k] [IsDomain k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (m : M) (a b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hb : b ≠ 0) (hab : (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m * b)
    (φ : (Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))ˣ)
    (hφ : (φ : Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b)) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a)))
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hnd : ¬ Disjoint (E.idealSheaf.support :
        Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
        (Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    E.ord φ = 0 := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair' p
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hrange := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) p hσ hσs hm₀ hray).2
  obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hnd
  have hχx : (⟨AddMonoidAlgebra.single m₀ 1, mem_supported_of_single' _ hm₀ 1⟩ :
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) ∉
      (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
        from E.genericPoint).asIdeal := by
    rw [coe_support_eq_closure' E] at hz1
    rw [hrange] at hz2
    have hle : (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p
        (σ : Set (𝕜 ⊗[ℤ] N)))) from E.genericPoint) ≤ z :=
      (PrimeSpectrum.le_iff_specializes _ _).2 (specializes_iff_mem_closure.2 hz1)
    intro hmem
    exact (PrimeSpectrum.mem_basicOpen _ z).1 hz2 (hle hmem)
  haveI : (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
        from E.genericPoint).asIdeal.IsPrime :=
    (show PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
        from E.genericPoint).isPrime
  obtain ⟨c, s, hs, hc, hcb⟩ := exists_mul_eq_of_not_mem
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hm₀
    (exists_eq_sub_nsmul p hσ hσs hm₀ hray) m a b hab _ hχx
  exact ord_eq_zero_of_mul_eq E a b c s hb hs hc hcb φ hφ

/-- **The divisor of a character.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, let
`m ∈ M`, and let `φ` be the unit `χ^m` of `K(X_σ)`, given by `φ · b = a` with `0 ≠ b ∈ k[P_σ]` and
`a = χ^m b`. Then the coefficient of `div(φ)` at every prime divisor `E` of `X_σ` is the sum of
`⟨m, v_ρ⟩` over the rays `ρ` of `σ`, with primitive generator `v_ρ`, whose toric divisor `D_ρ` is
`E`: that is, `div(χ^m) = ∑_{ρ ∈ σ(1)} ⟨m, v_ρ⟩ D_ρ`. -/
@[mmp "lem_tsr_monomial_divisor"]
public theorem PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character
    {k : Type*} [CommRing k] [IsDomain k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (m : M) (a b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hb : b ≠ 0) (hab : (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m * b)
    (φ : (Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))ˣ)
    (hφ : (φ : Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b)) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a)))
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    (Mori.principalDivisor φ).coeff E =
      ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
        (_ : PointedCone.IsRayOf p ρ σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
          ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
        p m v := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair' p
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  rw [Mori.coeff_principalDivisor]
  by_cases h : ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
        E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
  · obtain ⟨ρ, v, hρ, hv, hρv, hE⟩ := h
    have huniq : ∀ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N),
        (PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))) →
        ρ' = ρ ∧ v' = v := by
      rintro ρ' v' ⟨hρ', hv', hρv', hE'⟩
      have hρρ' : ρ' = ρ := by
        by_contra hne
        exact (PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor k hσ p hρ' hρ hne)
          (hE'.symm.trans hE)
      subst hρρ'
      exact ⟨rfl, (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs
        hρ').unique ⟨hv', hρv'⟩ ⟨hv, hρv⟩⟩
    have hsum : (∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N)
        (_ : PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
        p m v') = p m v := by
      rw [finsum_eq_single _ ρ]
      · rw [finsum_eq_single _ v]
        · rw [finsum_eq_dif, dif_pos ⟨hρ, hv, hρv, hE⟩]
        · intro v' hv'
          rw [finsum_eq_dif, dif_neg]
          intro hc
          exact hv' (huniq ρ v' hc).2
      · intro ρ' hρ'
        refine finsum_eq_zero_of_forall_eq_zero fun v' => ?_
        rw [finsum_eq_dif, dif_neg]
        exact fun hc => hρ' (huniq ρ' v' hc).1
    rw [hsum]
    have hord := PointedCone.IsRayOf.ord_eq_monomialValuation p hσ hρ hv hρv E hE
      (FractionRing (AddMonoidAlgebra k M)) a b hb φ hφ
    have hb' : algebraMap (AddMonoidAlgebra k M) (FractionRing (AddMonoidAlgebra k M))
        (b : AddMonoidAlgebra k M) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective (AddMonoidAlgebra k M)
        (FractionRing (AddMonoidAlgebra k M)))).2 ?_
      exact fun h0 => hb (Subtype.ext h0)
    rw [hab, map_mul, mul_div_assoc, div_self hb', mul_one, AddMonoidAlgebra.of'_apply,
      monomialValuation_single k p v (one_mem _) m] at hord
    exact_mod_cast hord
  · have hz : (∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N)
        (_ : PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
        p m v') = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun ρ' =>
        finsum_eq_zero_of_forall_eq_zero fun v' => ?_
      rw [finsum_eq_dif, dif_neg]
      exact fun hc => h ⟨ρ', v', hc⟩
    rw [hz]
    have hnd : ¬ Disjoint (E.idealSheaf.support :
        Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
        (Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) := by
      intro hd
      obtain ⟨ρ, hρ, hE⟩ := exists_isRayOf_idealSheaf_eq_toricDivisor_aux p hσ hσs E hd
      obtain ⟨v, hv, hρv⟩ := (PointedCone.IsRayOf.existsUnique_primitive_generator
        (p := p) hσ hσs hρ).exists
      exact h ⟨ρ, v, hρ, hv, hρv, hE⟩
    exact ord_eq_zero_of_not_disjoint p hσ hσs m a b hb hab φ hφ E hnd

end MMP

end
