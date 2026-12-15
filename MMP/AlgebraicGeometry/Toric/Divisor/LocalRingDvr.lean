module
public import MMP.Formalized.lem_tsr_monomial_valuation_is_valuation
public import MMP.Formalized.lem_tsr_monomial_valuation_monomial
public import MMP.Formalized.lem_tsr_saturation_algebra_domain
public import MMP.Formalized.lem_tsr_toric_divisor_local_ring
public import MMP.Formalized.lem_tsr_toric_orbit_ideal_prime
public import MMP.Formalized.lem_tsr_toric_variety_function_field

/-!
# The local ring of an affine toric variety at a toric divisor is a DVR

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly convex rational
polyhedral cone with monoid of lattice points `P_σ = σ^∨ ∩ M`, and let `ρ` be a ray of `σ`. The
orbit ideal `𝔭_ρ ⊆ k[P_σ]` of `ρ` is prime, and the localization `k[P_σ]_{𝔭_ρ}` is a discrete
valuation ring: it is the valuation ring of the monomial valuation `v_ρ` attached to the
primitive generator of `ρ`. Geometrically, the affine toric variety `X_σ` is regular in
codimension one along the toric divisor `D_ρ`, whose generic point is `𝔭_ρ`.

## Main results

* `PointedCone.IsRayOf.isDiscreteValuationRing_localizationAtPrime_orbitIdeal`: for a ray `ρ`
  of a strictly convex rational polyhedral cone `σ`, the orbit ideal `𝔭_ρ` of `k[P_σ]` is prime
  and `k[P_σ]_{𝔭_ρ}` is a discrete valuation ring.

## Implementation notes

The localization `k[P_σ]_{𝔭_ρ}` is Mathlib's `Localization.AtPrime`, which is only defined for a
prime ideal, and `IsDiscreteValuationRing` is only stated for a domain. The main result therefore
asserts, besides the discrete valuation property, that `𝔭_ρ` is prime and that the localization
is a domain, so that it carries no side conditions.

Where [CLS11] works over `ℂ` with cones in a real vector space, the coefficients here form any
domain `k` (the localization inverts the nonzero constants, so it only depends on the fraction
field of `k`) and the cone lives over any linearly ordered field `𝕜`; the lattice `N` is free of
finite rank and paired perfectly with `M`.

The cone `σ` is assumed strictly convex (`ConvexCone.Salient`), as cones are in [CLS11]. This
cannot be dropped: a line `ℓ` is a face of itself with one-dimensional span, so it counts as a
ray of `σ = ℓ` in the sense of `PointedCone.IsRayOf`, but its orbit ideal is `0` and the
localization is a field.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

open TensorProduct

public section

namespace MMP

private lemma isUnit_of_valuation_eq_zero {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (A : Subalgebra S K) (w : K → WithTop ℤ) (hA : ∀ x, x ∈ A ↔ 0 ≤ w x)
    (hinv : ∀ x : K, x ≠ 0 → w x⁻¹ + w x = 0) :
    ∀ (y : K) (hy : y ∈ A), y ≠ 0 → w y = 0 → IsUnit (⟨y, hy⟩ : A) := by
  intro y hy hy0 hwy
  have hyi : y⁻¹ ∈ A := (hA _).2 (by
    have := hinv y hy0
    rw [hwy, add_zero] at this
    exact this.ge)
  refine ⟨⟨⟨y, hy⟩, ⟨y⁻¹, hyi⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hy0)
  · exact Subtype.ext (inv_mul_cancel₀ hy0)

private lemma not_isUnit_of_valuation_eq_one {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (A : Subalgebra S K) (w : K → WithTop ℤ) (hne : ∀ x, x ≠ 0 → w x ≠ ⊤)
    (hmul : ∀ x y, w (x * y) = w x + w y) (hA : ∀ x, x ∈ A ↔ 0 ≤ w x) {π : K}
    (hπ : w π = 1) (hπA : π ∈ A) (hw1 : w 1 = 0) : ¬ IsUnit (⟨π, hπA⟩ : A) := by
  rintro ⟨u, hu⟩
  have h1 : (⟨π, hπA⟩ : A) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← hu]; exact u.mul_inv
  have h2 : π * (((u⁻¹ : Aˣ) : A) : K) = 1 := congrArg (fun z : A => (z : K)) h1
  have hb0 : (((u⁻¹ : Aˣ) : A) : K) ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne _ hb0)
  have h3 := hmul π (((u⁻¹ : Aˣ) : A) : K)
  rw [h2, hw1, hπ, ← hm] at h3
  have hnn := (hA _).1 (((u⁻¹ : Aˣ) : A)).2
  rw [← hm] at hnn
  norm_cast at h3 hnn
  omega

private lemma associated_pow_of_valuation {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (A : Subalgebra S K) (w : K → WithTop ℤ) (hne : ∀ x, x ≠ 0 → w x ≠ ⊤)
    (hmul : ∀ x y, w (x * y) = w x + w y) (hA : ∀ x, x ∈ A ↔ 0 ≤ w x) {π : K} (hπ0 : π ≠ 0)
    (hπA : π ∈ A) (hinv : ∀ x : K, x ≠ 0 → w x⁻¹ + w x = 0) (hpow : ∀ n : ℕ, w (π ^ n) = n)
    (hunit : ∀ (y : K) (hy : y ∈ A), y ≠ 0 → w y = 0 → IsUnit (⟨y, hy⟩ : A)) :
    ∀ {x : A}, x ≠ 0 → ∃ n : ℕ, Associated ((⟨π, hπA⟩ : A) ^ n) x := by
  intro x hx
  have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne _ hx0)
  have hm0 : (0 : ℤ) ≤ m := by
    have := (hA _).1 x.2
    rw [← hm] at this
    exact_mod_cast this
  have hpn : π ^ m.toNat ≠ 0 := pow_ne_zero _ hπ0
  set y : K := (x : K) * (π ^ m.toNat)⁻¹ with hy
  have hy0 : y ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hpn)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hne _ (inv_ne_zero hpn))
  have hr2 := hinv _ hpn
  rw [hpow, ← hr] at hr2
  have hr3 : r + (m.toNat : ℤ) = 0 := by exact_mod_cast hr2
  have hwy : w y = 0 := by
    rw [hy, hmul, ← hm, ← hr]
    exact_mod_cast (by omega : m + r = 0)
  have hyA : y ∈ A := (hA _).2 (by rw [hwy])
  obtain ⟨u, hu⟩ := hunit y hyA hy0 hwy
  refine ⟨m.toNat, u, ?_⟩
  apply Subtype.ext
  rw [hu]
  show π ^ m.toNat * y = x
  rw [hy, mul_comm (x : K)]
  exact mul_inv_cancel_left₀ hpn _

/-- A subalgebra `A` of a field `K` that is the set of nonnegative elements of a `ℤ`-valued
additive valuation `w` (finite on nonzero elements) taking the value `1` somewhere is a discrete
valuation ring. -/
private lemma isDiscreteValuationRing_of_valuation {S K : Type*} [CommRing S] [Field K]
    [Algebra S K] (A : Subalgebra S K) (w : K → WithTop ℤ)
    (hne : ∀ x, x ≠ 0 → w x ≠ ⊤) (hmul : ∀ x y, w (x * y) = w x + w y)
    (hA : ∀ x, x ∈ A ↔ 0 ≤ w x) {π : K} (hπ : w π = 1) :
    IsDiscreteValuationRing A := by
  have hw1 : w 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one] at h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hne 1 one_ne_zero)
    rw [← ha] at h ⊢
    norm_cast at h ⊢
    omega
  have hπ0 : π ≠ 0 := by
    intro h
    have h2 := hmul 0 0
    rw [mul_zero] at h2
    rw [h] at hπ
    rw [hπ] at h2
    norm_cast at h2
  have hinv : ∀ x : K, x ≠ 0 → w x⁻¹ + w x = 0 := by
    intro x hx
    have := hmul x⁻¹ x
    rw [inv_mul_cancel₀ hx, hw1] at this
    exact this.symm
  have hpow : ∀ n : ℕ, w (π ^ n) = n := by
    intro n
    induction n with
    | zero => simp [hw1]
    | succ n ih =>
      rw [pow_succ, hmul, ih, hπ]
      push_cast
      rfl
  have hπA : π ∈ A := (hA _).2 (by rw [hπ]; exact zero_le_one)
  have hunit := isUnit_of_valuation_eq_zero A w hA hinv
  haveI : IsDomain A := inferInstance
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, hπA⟩, ⟨not_isUnit_of_valuation_eq_one A w hne hmul hA hπ hπA hw1, ?_⟩,
    associated_pow_of_valuation A w hne hmul hA hπ0 hπA hinv hpow
      hunit⟩
  · intro a b hab
    have h2 : π = (a : K) * (b : K) := congrArg (fun z : A => (z : K)) hab
    have ha0 : (a : K) ≠ 0 := fun h => hπ0 (by rw [h2, h, zero_mul])
    have hb0 : (b : K) ≠ 0 := fun h => hπ0 (by rw [h2, h, mul_zero])
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne _ ha0)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hne _ hb0)
    have h3 := hmul (a : K) (b : K)
    rw [← h2, hπ, ← hm, ← hn] at h3
    have ha1 := (hA _).1 a.2
    have hb1 := (hA _).1 b.2
    rw [← hm] at ha1
    rw [← hn] at hb1
    norm_cast at h3 ha1 hb1
    by_cases hm0 : m = 0
    · exact Or.inl (hunit (a : K) a.2 ha0 (by rw [← hm, hm0]; rfl))
    · have hn0 : n = 0 := by omega
      exact Or.inr (hunit (b : K) b.2 hb0 (by rw [← hn, hn0]; rfl))

/-- Let `ρ` be a ray of a strictly convex rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`. Then the
orbit ideal `𝔭_ρ` of `k[P_σ]` is prime and the localization `k[P_σ]_{𝔭_ρ}` is a discrete
valuation ring. -/
@[mmp "lem_tsr_toric_divisor_local_dvr"]
public theorem PointedCone.IsRayOf.isDiscreteValuationRing_localizationAtPrime_orbitIdeal
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hρ : PointedCone.IsRayOf p ρ σ) (k : Type*) [CommRing k] [IsDomain k] :
    ∃ (_ : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).IsPrime)
      (_ : IsDomain (Localization.AtPrime
        (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))))),
      IsDiscreteValuationRing (Localization.AtPrime
        (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)))) := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  obtain ⟨v, ⟨hv, hρv⟩, -⟩ :=
    PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs hρ
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  have hprime := isPrime_orbitIdeal k 𝕜 p hF
  haveI := hprime
  have hS : (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl ≤
      nonZeroDivisors (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    Ideal.primeCompl_le_nonZeroDivisors _
  haveI hdom : IsDomain (Localization.AtPrime
      (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)))) :=
    IsLocalization.isDomain_localization hS
  refine ⟨hprime, hdom, ?_⟩
  haveI hFR : IsFractionRing
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (FractionRing (AddMonoidAlgebra k M)) :=
    PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ hσs k _
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : M, p m₁ v = 1 := by
    obtain ⟨n, b, hb⟩ := PointedCone.IsRayOf.exists_basis_apply_zero_eq hρ ⟨hv, hρv⟩
    obtain ⟨m₁, hm₁⟩ := (LinearMap.IsPerfPair.bijective_left p).2 (b.coord 0)
    refine ⟨m₁, ?_⟩
    rw [hm₁, ← hb]
    simp
  have hπ : monomialValuation k p v (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M)) (AddMonoidAlgebra.single m₁ (1 : k))) = 1 := by
    rw [monomialValuation_single k p v (one_mem _) m₁, hm₁]
    simp
  have hval := monomialValuation_ne_top_and_mul (K := FractionRing (AddMonoidAlgebra k M)) k p v
  let A := Localization.subalgebra.ofField (FractionRing (AddMonoidAlgebra k M))
    (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl hS
  have hA : ∀ x : FractionRing (AddMonoidAlgebra k M),
      x ∈ A ↔ 0 ≤ monomialValuation k p v x := by
    intro x
    refine Iff.trans ?_ (Set.ext_iff.1
      (PointedCone.IsRayOf.localization_eq_setOf_monomialValuation_nonneg p hσ hρ hv hρv k
        (FractionRing (AddMonoidAlgebra k M))) x)
    constructor <;> rintro ⟨a, s, hs, hx⟩ <;> exact ⟨a, s, hs, hx⟩
  haveI : IsDiscreteValuationRing A :=
    isDiscreteValuationRing_of_valuation A (monomialValuation k p v) hval.1 hval.2 hA hπ
  let e : Localization.AtPrime
      (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))) ≃ₐ[
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))] A :=
    IsLocalization.algEquiv (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
      (ρ : Set (𝕜 ⊗[ℤ] N))).primeCompl _ _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

end MMP

end
