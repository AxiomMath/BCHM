module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.RationalCone.FaceToricMonoid
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays

/-!
# The torus is a principal open subset of an affine toric variety

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a cone with toric monoid
`P_σ = σ^∨ ∩ M`, and let `m₀ ∈ P_σ` satisfy `⟨m₀, v_ρ⟩ ≥ 1` for every ray `ρ ∈ σ(1)`, where
`v_ρ` is the primitive generator of `ρ`. Then the morphism
`ι_σ : T_N = Spec ℂ[M] → X_σ = Spec ℂ[P_σ]` induced by the inclusion `ℂ[P_σ] ⊆ ℂ[M]` is an open
immersion whose image is the principal open set `D(χ^{m₀})`. Indeed the face `σ ∩ m₀^⊥` is `{0}`,
so `ℂ[P_σ][χ^{-m₀}] = ℂ[M]`.

## Main results

* `PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen`: for a salient
  rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and `m₀ ∈ toricMonoid 𝕜 p σ` pairing to at least `1` with
  every primitive ray generator, `Spec` of the inclusion `k[P_σ] → k[M]` is an open immersion with
  range `D(χ^{m₀})`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; the lattice is encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`
with `N` finite and free. The monoid `P_σ` is `toricMonoid 𝕜 p σ`, the variety `X_σ` is
`affineToricVariety k 𝕜 p σ`, the torus is `Spec k[M]`, and `ι_σ` is `Spec.map` of the inclusion
`(supportedSubalgebra k P_σ).val`. The character `χ^{m₀} = AddMonoidAlgebra.of' k M m₀` is viewed
as an element of `k[P_σ]`, and `D(χ^{m₀})` is `PrimeSpectrum.basicOpen` of it. The primitive
generator `v_ρ` of a ray `ρ` is recorded by its defining property, as in
`PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators`. Since `Scheme.Hom.opensRange`
presupposes an open immersion, the image is stated as the set-theoretic range of the underlying
map.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

private lemma mem_supported_of_single {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {q : M} (hq : q ∈ P) (c : k) :
    AddMonoidAlgebra.single q c ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

private lemma isLocalization_away_of_forall_sub {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {m₀ : M} (hm₀ : m₀ ∈ P)
    (h : ∀ x : M, ∃ q ∈ P, ∃ n : ℕ, x = q - n • m₀)
    (x : supportedSubalgebra k P) (hx : (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m₀) :
    IsLocalization.Away x (AddMonoidAlgebra k M) := by
  classical
  have hxu : IsUnit (AddMonoidAlgebra.of' k M m₀) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-m₀) 1) ?_
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  have hpow : ∀ n : ℕ, ((x ^ n : supportedSubalgebra k P) : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.single (n • m₀) 1 := by
    intro n
    rw [Subalgebra.coe_pow, hx, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow]
    simp
  have key : ∀ z : AddMonoidAlgebra k M, ∃ n : ℕ, ∃ a : supportedSubalgebra k P,
      z * AddMonoidAlgebra.single (n • m₀) 1 = (a : AddMonoidAlgebra k M) := by
    intro z
    refine AddMonoidAlgebra.induction_on (motive := fun z : AddMonoidAlgebra k M => ∃ n : ℕ,
      ∃ a : supportedSubalgebra k P,
      z * AddMonoidAlgebra.single (n • m₀) 1 = (a : AddMonoidAlgebra k M)) z ?_ ?_ ?_
    · intro m
      obtain ⟨q, hq, n, hqn⟩ := h m
      refine ⟨n, ⟨AddMonoidAlgebra.single q 1, mem_supported_of_single P hq 1⟩, ?_⟩
      show _ = AddMonoidAlgebra.single q 1
      rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, toAdd_ofAdd, hqn]
      simp
    · intro f g hf hg
      obtain ⟨n₁, a₁, h₁⟩ := hf
      obtain ⟨n₂, a₂, h₂⟩ := hg
      refine ⟨n₁ + n₂, ⟨(a₁ : AddMonoidAlgebra k M) * AddMonoidAlgebra.single (n₂ • m₀) 1 +
        (a₂ : AddMonoidAlgebra k M) * AddMonoidAlgebra.single (n₁ • m₀) 1, ?_⟩, ?_⟩
      · refine add_mem (mul_mem a₁.2 ?_) (mul_mem a₂.2 ?_)
        · exact mem_supported_of_single P (P.nsmul_mem hm₀ _) 1
        · exact mem_supported_of_single P (P.nsmul_mem hm₀ _) 1
      · show (f + g) * _ = _ + _
        rw [← h₁, ← h₂]
        simp only [add_mul, mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, add_smul]
        rw [add_comm (n₂ • m₀) (n₁ • m₀)]
    · intro r f hf
      obtain ⟨n, a, ha⟩ := hf
      refine ⟨n, ⟨r • (a : AddMonoidAlgebra k M), ?_⟩, ?_⟩
      · exact (supportedSubalgebra k P).smul_mem a.2 r
      · show (r • f) * _ = r • _
        rw [smul_mul_assoc, ha]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    show IsUnit ((algebraMap _ (AddMonoidAlgebra k M)) (x ^ n))
    have : algebraMap (supportedSubalgebra k P) (AddMonoidAlgebra k M) (x ^ n) =
        ((x ^ n : supportedSubalgebra k P) : AddMonoidAlgebra k M) := rfl
    rw [this, Subalgebra.coe_pow, hx]
    exact hxu.pow n
  · intro z
    obtain ⟨n, a, ha⟩ := key z
    refine ⟨(a, ⟨x ^ n, n, rfl⟩), ?_⟩
    show z * ((x ^ n : supportedSubalgebra k P) : AddMonoidAlgebra k M) = (a : AddMonoidAlgebra k M)
    rw [hpow, ha]
  · intro a b hab
    refine ⟨1, ?_⟩
    have : (a : AddMonoidAlgebra k M) = b := hab
    simp [Subtype.ext this]

/-- **The torus is the principal open set `D(χ^{m₀})`.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient
rational polyhedral cone and let `m₀ ∈ P_σ` satisfy `1 ≤ ⟨m₀, v_ρ⟩` for the primitive generator
`v_ρ` of every ray `ρ` of `σ`. Then `ι_σ : Spec k[M] → X_σ` is an open immersion with image
`D(χ^{m₀})`. -/
@[mmp "lem_tsr_torus_open"]
public theorem PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m₀ : M} (hm₀ : m₀ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) :
        Spec (.of (AddMonoidAlgebra k M)) ⟶ affineToricVariety k 𝕜 p σ) ∧
      Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
        ((PrimeSpectrum.basicOpen (⟨AddMonoidAlgebra.of' k M m₀, by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₀)⟩ :
            supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) :
          Set (PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) := by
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
  have hall : ∀ x : M, ∃ q ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)), ∃ n : ℕ,
      x = q - n • m₀ := by
    intro x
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
  have hmem0 : AddMonoidAlgebra.of' k M m₀ ∈
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
    rw [AddMonoidAlgebra.of'_apply]; exact mem_supported_of_single _ hm₀ 1
  haveI := isLocalization_away_of_forall_sub (k := k) _ hm₀ hall ⟨_, hmem0⟩ rfl
  refine ⟨IsOpenImmersion.of_isLocalization (⟨_, hmem0⟩ :
    supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))), ?_⟩
  exact PrimeSpectrum.localization_away_comap_range (AddMonoidAlgebra k M)
    (⟨_, hmem0⟩ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))

end MMP

end
