module
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.Analysis.Convex.RationalCone.FaceLatticeFunctionals
public import MMP.Analysis.Convex.RationalCone.RayGeneratorBasis
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationWellDefined

/-!
# The local ring of an affine toric variety along a toric divisor

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone with monoid of lattice points `P_σ = σ^∨ ∩ M`, and let `ρ` be a ray of `σ` with primitive
generator `v_ρ ∈ N`. The localization `ℂ[P_σ]_{𝔭_ρ}` of the semigroup algebra `ℂ[P_σ]` at the
orbit ideal `𝔭_ρ` of `ρ`, viewed inside the field of rational functions `ℂ(M)`, is the valuation
ring `𝒪_{v_ρ} = {φ | v_ρ(φ) ≥ 0}` of the monomial valuation `v_ρ`. Thus the local ring of the
affine toric variety `Spec ℂ[P_σ]` at the generic point of the toric divisor `V(𝔭_ρ)` is a
discrete valuation ring whose valuation is `v_ρ`.

## Main results

* `PointedCone.IsRayOf.localization_eq_setOf_monomialValuation_nonneg`: for a ray `ρ` of a
  rational polyhedral cone `σ` with primitive generator `v`, the fractions `a / s` with
  `a, s ∈ k[P_σ]` and `s ∉ 𝔭_ρ` are exactly the `φ ∈ K` with `0 ≤ v_ρ(φ)`.

## Implementation notes

The semigroup algebra `k[P_σ]` is `supportedSubalgebra k (toricMonoid 𝕜 p σ)`, the orbit ideal
`𝔭_ρ` is `orbitIdeal k 𝕜 p σ ρ`, and the valuation `v_ρ` is `monomialValuation k p v`. The field
`ℂ(M)` is any field `K` with `IsFractionRing k[M] K`, and `k[P_σ]` acts on `K` through the
inclusion `k[P_σ] ⊆ k[M]`. The localization `k[P_σ]_{𝔭_ρ}` as a subring of `K` is written as its
set of elements `algebraMap a * (algebraMap s)⁻¹` with `a, s ∈ k[P_σ]` and `s ∉ 𝔭_ρ`; this is the
carrier of Mathlib's `Localization.subalgebra.ofField K 𝔭_ρ.primeCompl _`, and the set form needs
neither `IsFractionRing k[P_σ] K` nor primality of `𝔭_ρ` in the statement. The ring `𝒪_{v_ρ}` is
`{φ | 0 ≤ monomialValuation k p v φ}`, which contains `0` since its value there is `⊤`.

The primitive generator `v` of `ρ` is described by its defining property, as in
`PointedCone.IsRayOf`: `ρ ∩ N = {n v | n ∈ ℕ}` and `ρ = 𝕜_{≥0} v`. The coefficient field
`ℂ` is generalized to any domain `k`, and `ℝ` to any linearly ordered field `𝕜`; the lattice
`N` is free of finite rank and paired perfectly with `M`. Strict convexity of `σ` is not
assumed, since it follows from the existence of a ray with a primitive generator: the lineality
space of `σ` lies in every face, hence in `ρ = 𝕜_{≥0} v` with `v ≠ 0`, so it is zero.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

open TensorProduct

public section

namespace MMP

open scoped Pointwise

private lemma monomialValuation_div_aux {k M N K : Type*} [CommRing k] [Nontrivial k]
    [AddCommGroup M] [AddCommGroup N] [Field K] [Algebra (AddMonoidAlgebra k M) K]
    [IsFractionRing (AddMonoidAlgebra k M) K] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N)
    (f g : AddMonoidAlgebra k M) (hg : g ≠ 0) :
    monomialValuation k p u (algebraMap _ K f / algebraMap _ K g) =
      f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) -
        g.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) := by
  classical
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap _ K f / algebraMap _ K g)
  set s := IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap _ K f / algebraMap _ K g) with hs
  have hb : (s.2 : AddMonoidAlgebra k M) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hinj := IsFractionRing.injective (AddMonoidAlgebra k M) K
  have hbK : algebraMap (AddMonoidAlgebra k M) K (s.2 : AddMonoidAlgebra k M) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hb
  have hgK : algebraMap (AddMonoidAlgebra k M) K g ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg
  have h : algebraMap _ K s.1 / algebraMap _ K (s.2 : AddMonoidAlgebra k M) =
      algebraMap _ K f / algebraMap _ K g := by
    rw [← hspec]; field_simp
  exact infDegree_sub_infDegree_eq_of_div_eq p u hb hg h

section ray

variable {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
  [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}

private lemma pairing_one_tmul_aux (v : N) (m : M) :
    pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] m) = ((p m v : ℤ) : 𝕜) := by
  simp

private lemma tmul_mem_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ := by
  obtain ⟨m', -, hm'⟩ := hρ.1
  have h1 : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    rw [hρv]; exact _root_.PointedCone.subset_hull rfl
  rw [hm'] at h1
  exact h1.1

private lemma nonneg_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {m : M}
    (hm : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) : 0 ≤ p m v := by
  have := (show ∀ u ∈ (σ : Set (𝕜 ⊗[ℤ] N)),
      0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) from hm) _ (tmul_mem_aux p hρ hρv)
  rw [pairing_one_tmul_aux] at this
  exact_mod_cast this

private lemma exists_pairing_ne_iff_aux (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    (m : M) :
    (∃ u ∈ (ρ : Set (𝕜 ⊗[ℤ] N)), pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) ≠ 0) ↔
      p m v ≠ 0 := by
  constructor
  · rintro ⟨u, hu, h⟩ h0
    rw [hρv, SetLike.mem_coe, PointedCone.mem_hull_singleton] at hu
    obtain ⟨r, -, rfl⟩ := hu
    apply h
    have : (r • ((1 : 𝕜) ⊗ₜ[ℤ] v) : 𝕜 ⊗[ℤ] N) = (r : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) := rfl
    rw [this, map_smul, LinearMap.smul_apply, pairing_one_tmul_aux, h0]
    simp
  · intro h
    refine ⟨(1 : 𝕜) ⊗ₜ[ℤ] v, ?_, ?_⟩
    · rw [hρv]; exact _root_.PointedCone.subset_hull rfl
    · rw [pairing_one_tmul_aux]; exact_mod_cast h

private lemma tmul_ne_zero_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0 := by
  intro h0
  have : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro y hy
    rw [hρv, SetLike.mem_coe, PointedCone.mem_hull_singleton] at hy
    obtain ⟨r, -, rfl⟩ := hy
    rw [h0]; simp
  have h2 := hρ.2
  rw [this] at h2
  simp at h2

private lemma salient_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := by
  intro x hx hx0 hnx
  obtain ⟨m', hm', hset⟩ := hρ.1
  have h1 : 0 ≤ pairingBaseChange 𝕜 p.flip x m' := PointedCone.mem_dual.1 hm' hx
  have h2 : 0 ≤ pairingBaseChange 𝕜 p.flip (-x) m' := PointedCone.mem_dual.1 hm' hnx
  rw [map_neg, LinearMap.neg_apply] at h2
  have h3 : pairingBaseChange 𝕜 p.flip x m' = 0 := le_antisymm (by linarith) h1
  have h4 : pairingBaseChange 𝕜 p.flip (-x) m' = 0 := by
    rw [map_neg, LinearMap.neg_apply, h3, neg_zero]
  have hxρ : x ∈ ρ := by
    have : x ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by rw [hset]; exact ⟨hx, h3⟩
    exact this
  have hnxρ : -x ∈ ρ := by
    have : -x ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by rw [hset]; exact ⟨hnx, h4⟩
    exact this
  rw [hρv, PointedCone.mem_hull_singleton] at hxρ hnxρ
  obtain ⟨r, hr, hrx⟩ := hxρ
  obtain ⟨r', hr', hrx'⟩ := hnxρ
  have hw := tmul_ne_zero_aux p hρ hρv
  have hsum : (r + r' : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) = 0 := by
    have e1 : (r : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) = x := hrx
    have e2 : (r' : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) = -x := hrx'
    rw [add_smul, e1, e2]; simp
  have hr0 : (r : 𝕜) + r' = 0 := (smul_eq_zero.1 hsum).resolve_right hw
  have hr00 : (r : 𝕜) = 0 := le_antisymm (by linarith [(hr' : (0 : 𝕜) ≤ r')]) hr
  apply hx0
  rw [← hrx]
  show (r : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) = 0
  rw [hr00, zero_smul]

private lemma pos_of_ne_aux [Module.Free ℤ N]
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    {m' : M} (hm' : m' ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hset : (ρ : Set (𝕜 ⊗[ℤ] N)) =
      (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m') = 0})
    {ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hρ' : PointedCone.IsRayOf p ρ' σ) {v' : N}
    (hv' : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v'))
    (hρv' : ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'}) (hne : v' ≠ v) :
    0 < p m' v' := by
  have hnn := nonneg_aux p hρ' hρv' hm'
  refine lt_of_le_of_ne hnn (fun h0 => hne ?_)
  have hv'0 : v' ≠ 0 := by
    rintro rfl
    exact tmul_ne_zero_aux p hρ' hρv' (by simp)
  have hmem : (1 : 𝕜) ⊗ₜ[ℤ] v' ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    rw [hset]
    refine ⟨tmul_mem_aux p hρ' hρv', ?_⟩
    show pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v') ((1 : 𝕜) ⊗ₜ[ℤ] m') = 0
    rw [pairing_one_tmul_aux, ← h0]; simp
  have hmem' : v' ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hmem
  rw [hv] at hmem'
  obtain ⟨a, ha⟩ := hmem'
  simp only at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hv'0 (by simpa using ha.symm)
  have hvmem : v ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) := by
    show (1 : 𝕜) ⊗ₜ[ℤ] v ∈ ρ'
    rw [hρv', PointedCone.mem_hull_singleton]
    refine ⟨((a : ℕ) : 𝕜)⁻¹, by positivity, ?_⟩
    have h1 : (1 : 𝕜) ⊗ₜ[ℤ] v' = ((a : ℕ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
      rw [← ha, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    have hacast : ((a : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast ha0
    show ((a : ℕ) : 𝕜)⁻¹ • ((1 : 𝕜) ⊗ₜ[ℤ] v') = _
    rw [h1, smul_smul, inv_mul_cancel₀ hacast, one_smul]
  rw [hv'] at hvmem
  obtain ⟨b, hb⟩ := hvmem
  simp only at hb
  have h1 : (a * b) • v' = (1 : ℕ) • v' := by
    rw [mul_smul, hb, ha, one_smul]
  have h2 : ((a * b : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
    apply smul_left_injective ℤ hv'0
    simpa only [natCast_zsmul] using h1
  have hab : a * b = 1 := by exact_mod_cast h2
  have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
  rw [ha1, one_smul] at ha
  exact ha.symm

private lemma mem_of_coeff_ne_aux {R : Type*} [CommSemiring R] (S : AddSubmonoid M)
    (s : supportedSubalgebra R S) {m : M} (h : (s : AddMonoidAlgebra R M).coeff m ≠ 0) :
    m ∈ S := by
  classical
  have hs : (s : AddMonoidAlgebra R M) ∈ AddMonoidAlgebra.supported R R (S : Set M) := s.2
  rw [AddMonoidAlgebra.mem_supported] at hs
  exact hs (Finsupp.mem_support_iff.2 h)

private lemma single_mem_aux {R : Type*} [CommSemiring R] (S : AddSubmonoid M) {m : M}
    (hm : m ∈ S) (c : R) : AddMonoidAlgebra.single m c ∈ supportedSubalgebra R S := by
  classical
  show _ ∈ AddMonoidAlgebra.supported R R (S : Set M)
  rw [AddMonoidAlgebra.mem_supported]
  intro x hx
  rw [Finset.mem_coe, AddMonoidAlgebra.coeff_single] at hx
  have := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton] at this
  subst this
  exact hm

private lemma pos_pairing_of_mem_orbitIdeal_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {k : Type*} [CommRing k]
    (x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hx : x ∈ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))) :
    ∀ m, (x : AddMonoidAlgebra k M).coeff m ≠ 0 → 0 < p m v := by
  classical
  unfold orbitIdeal at hx
  refine Submodule.span_induction (p := fun (x : supportedSubalgebra k
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) _ => ∀ m,
    (x : AddMonoidAlgebra k M).coeff m ≠ 0 → 0 < p m v) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨m0, ⟨hm0, hu⟩, hy⟩ m hm
    have hy' : (y : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m0 1 := hy.symm
    rw [hy', AddMonoidAlgebra.coeff_single_apply] at hm
    have : m0 = m := by
      by_contra hne
      exact hm (if_neg hne)
    subst this
    exact lt_of_le_of_ne (nonneg_aux p hρ hρv hm0)
      (Ne.symm ((exists_pairing_ne_iff_aux p hρv m0).1 hu))
  · intro m hm
    simp at hm
  · intro x y _ _ hx hy m hm
    have : ((x + y : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
        AddMonoidAlgebra k M).coeff m = (x : AddMonoidAlgebra k M).coeff m +
          (y : AddMonoidAlgebra k M).coeff m := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [this] at hm
    by_cases h1 : (x : AddMonoidAlgebra k M).coeff m = 0
    · rw [h1, zero_add] at hm
      exact hy m hm
    · exact hx m h1
  · intro a x _ hx m hm
    have hmul : ((a • x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
        AddMonoidAlgebra k M) = (a : AddMonoidAlgebra k M) * (x : AddMonoidAlgebra k M) := rfl
    rw [hmul] at hm
    have hmem : m ∈ (a : AddMonoidAlgebra k M).coeff.support +
        (x : AddMonoidAlgebra k M).coeff.support :=
      AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hm)
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.1 hmem
    have h1 := nonneg_aux p hρ hρv
      (mem_of_coeff_ne_aux _ a (Finsupp.mem_support_iff.1 hm1))
    have h2 := hx m2 (Finsupp.mem_support_iff.1 hm2)
    rw [map_add, LinearMap.add_apply]
    omega

private lemma exists_mem_orbitIdeal_single_aux
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {k : Type*} [CommRing k] (m : M)
    (c : k) (hm : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (hp : p m v ≠ 0) :
    ∃ t : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      t ∈ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
        (t : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m c := by
  classical
  have hone : (AddMonoidAlgebra.single m (1 : k)) ∈
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    single_mem_aux _ hm 1
  have hc : (AddMonoidAlgebra.single (0 : M) c) ∈
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    single_mem_aux _ (zero_mem _) c
  refine ⟨⟨_, hc⟩ * ⟨_, hone⟩, ?_, ?_⟩
  · refine Ideal.mul_mem_left _ _ ?_
    unfold orbitIdeal
    refine Ideal.subset_span ⟨m, ⟨hm, ?_⟩, rfl⟩
    exact (exists_pairing_ne_iff_aux p hρv m).2 hp
  · show AddMonoidAlgebra.single (0 : M) c * AddMonoidAlgebra.single m 1 = _
    rw [AddMonoidAlgebra.single_mul_single]
    simp

private lemma exists_mem_orbitIdeal_sum_aux
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {k : Type*} [CommRing k]
    (s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (h : ∀ m, (s : AddMonoidAlgebra k M).coeff m ≠ 0 → p m v ≠ 0) :
    ∀ T : Finset M, (∀ m ∈ T, (s : AddMonoidAlgebra k M).coeff m ≠ 0) →
      ∃ t : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        t ∈ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
          (t : AddMonoidAlgebra k M) = ∑ m ∈ T,
            AddMonoidAlgebra.single m ((s : AddMonoidAlgebra k M).coeff m) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨0, Submodule.zero_mem _, by simp⟩
  | insert a T haT ih =>
    intro hT
    obtain ⟨t, ht, hte⟩ := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have ha := hT a (Finset.mem_insert_self a T)
    obtain ⟨t', ht', hte'⟩ := exists_mem_orbitIdeal_single_aux p hρv a
      ((s : AddMonoidAlgebra k M).coeff a) (mem_of_coeff_ne_aux _ s ha) (h a ha)
    refine ⟨t + t', Submodule.add_mem _ ht ht', ?_⟩
    rw [Finset.sum_insert haT]
    show (t : AddMonoidAlgebra k M) + (t' : AddMonoidAlgebra k M) = _
    rw [hte, hte', add_comm]

private lemma mem_orbitIdeal_iff_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {k : Type*} [CommRing k]
    (s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    s ∈ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ↔
      ∀ m, (s : AddMonoidAlgebra k M).coeff m ≠ 0 → p m v ≠ 0 := by
  classical
  refine ⟨fun hs m hm => (pos_pairing_of_mem_orbitIdeal_aux p hρ hρv s hs m hm).ne', fun h => ?_⟩
  obtain ⟨t, ht, hte⟩ := exists_mem_orbitIdeal_sum_aux p hρv s h
    (s : AddMonoidAlgebra k M).coeff.support fun m hm => Finsupp.mem_support_iff.1 hm
  have hsum : ∑ m ∈ (s : AddMonoidAlgebra k M).coeff.support,
      AddMonoidAlgebra.single m ((s : AddMonoidAlgebra k M).coeff m) = (s : AddMonoidAlgebra k M) :=
    AddMonoidAlgebra.sum_single (s : AddMonoidAlgebra k M)
  have : t = s := Subtype.ext (hte.trans hsum)
  rwa [← this]

private lemma subset_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    (k : Type*) [CommRing k] [IsDomain k] (K : Type*) [Field K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K] :
    {φ : K | ∃ a s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        s ∉ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
        φ = algebraMap _ K a * (algebraMap _ K s)⁻¹} ⊆
      {φ : K | 0 ≤ monomialValuation k p v φ} := by
  classical
  rintro φ ⟨a, s, hs, rfl⟩
  have hs0 : (s : AddMonoidAlgebra k M) ≠ 0 := by
    intro h
    apply hs
    have : s = 0 := Subtype.ext h
    rw [this]; exact Submodule.zero_mem _
  have hIs : (s : AddMonoidAlgebra k M).infDegree (fun m => ((p m v : ℤ) : WithTop ℤ)) = 0 := by
    obtain ⟨m, hm, hpm⟩ : ∃ m, (s : AddMonoidAlgebra k M).coeff m ≠ 0 ∧ p m v = 0 := by
      by_contra hcon
      push Not at hcon
      exact hs ((mem_orbitIdeal_iff_aux p hρ hρv s).2 hcon)
    apply le_antisymm
    · have := Finset.inf_le (f := fun m => ((p m v : ℤ) : WithTop ℤ))
        (Finsupp.mem_support_iff.2 hm)
      rw [hpm] at this
      exact this
    · refine Finset.le_inf (fun m hm => ?_)
      have := nonneg_aux p hρ hρv (mem_of_coeff_ne_aux _ s (Finsupp.mem_support_iff.1 hm))
      exact_mod_cast this
  have hdiv : algebraMap (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) K a *
      (algebraMap (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) K s)⁻¹ =
      algebraMap (AddMonoidAlgebra k M) K (a : AddMonoidAlgebra k M) /
        algebraMap (AddMonoidAlgebra k M) K (s : AddMonoidAlgebra k M) := by
    rw [div_eq_mul_inv]; rfl
  show 0 ≤ monomialValuation k p v _
  rw [hdiv, monomialValuation_div_aux p v _ _ hs0, hIs]
  simp only [sub_zero]
  refine Finset.le_inf (fun m hm => ?_)
  have := nonneg_aux p hρ hρv (mem_of_coeff_ne_aux _ a (Finsupp.mem_support_iff.1 hm))
  exact_mod_cast this

private lemma mem_supportedSubalgebra_aux {R : Type*} [CommSemiring R] (S : AddSubmonoid M)
    (f : AddMonoidAlgebra R M) (h : ∀ m, f.coeff m ≠ 0 → m ∈ S) :
    f ∈ supportedSubalgebra R S := by
  classical
  show _ ∈ AddMonoidAlgebra.supported R R (S : Set M)
  rw [AddMonoidAlgebra.mem_supported]
  intro m hm
  exact h m (Finsupp.mem_support_iff.1 hm)

private lemma coeff_shift_aux {k : Type*} [CommRing k] (x : M) (f : AddMonoidAlgebra k M)
    (μ : M) : (AddMonoidAlgebra.single x (1 : k) * f).coeff (x + μ) = f.coeff μ := by
  rw [AddMonoidAlgebra.coeff_single_mul_add]; simp

private lemma exists_of_coeff_shift_aux {k : Type*} [CommRing k] (x : M)
    (f : AddMonoidAlgebra k M) {m : M} (h : (AddMonoidAlgebra.single x (1 : k) * f).coeff m ≠ 0) :
    ∃ μ, f.coeff μ ≠ 0 ∧ m = x + μ := by
  refine ⟨-x + m, ?_, by simp⟩
  rw [← coeff_shift_aux x f (-x + m), add_neg_cancel_left]
  exact h

private lemma exists_pairing_eq_one_aux [Module.Free ℤ N] [Module.Finite ℤ N] [p.IsPerfPair]
    (hρ : PointedCone.IsRayOf p ρ σ)
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) : ∃ m₁ : M, p m₁ v = 1 := by
  obtain ⟨n, b, hb⟩ := PointedCone.IsRayOf.exists_basis_apply_zero_eq hρ ⟨hv, hρv⟩
  obtain ⟨m₁, hm₁⟩ := (LinearMap.IsPerfPair.bijective_left p).2 (b.coord 0)
  refine ⟨m₁, ?_⟩
  rw [hm₁, ← hb]
  simp

private lemma pairing_eq_zero_aux (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    {m' : M}
    (hset : (ρ : Set (𝕜 ⊗[ℤ] N)) =
      (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m') = 0}) :
    p m' v = 0 := by
  have h1 : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    show (1 : 𝕜) ⊗ₜ[ℤ] v ∈ ρ
    rw [hρv]
    exact _root_.PointedCone.subset_hull rfl
  rw [hset] at h1
  have h2 : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] m') = 0 := h1.2
  rw [pairing_one_tmul_aux] at h2
  exact_mod_cast h2

private lemma finite_primitive_generators_aux [Module.Free ℤ N] [Module.Finite ℤ N]
    [p.IsPerfPair] [Module.Finite ℤ M] (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    {v' : N | ∃ ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ' σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
      ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'}}.Finite := by
  refine ((hσ.finite_setOf_isRayOf (R := ℤ) p).biUnion
    (t := fun ρ' => {v' : N | TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) =
      Set.range (fun n : ℕ => n • v') ∧ ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'}}) ?_).subset
    ?_
  · intro ρ' hρ'
    exact Set.Subsingleton.finite (fun a ha b hb =>
      (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs hρ').unique ha hb)
  · rintro v' ⟨ρ', hρ', h1, h2⟩
    exact Set.mem_iUnion₂.2 ⟨ρ', hρ', h1, h2⟩

private lemma exists_min_pairing_aux {k : Type*} [CommRing k] [IsDomain k] {K : Type*} [Field K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K]
    (f g : AddMonoidAlgebra k M) (hg0 : g ≠ 0)
    (hφ : 0 ≤ monomialValuation k p v
      (algebraMap (AddMonoidAlgebra k M) K f / algebraMap (AddMonoidAlgebra k M) K g)) :
    ∃ μ0 ∈ g.coeff.support, ∀ μ, (f.coeff μ ≠ 0 ∨ g.coeff μ ≠ 0) → p μ0 v ≤ p μ v := by
  classical
  rw [monomialValuation_div_aux p v f g hg0] at hφ
  obtain ⟨μ0, hμ0, hI⟩ := Finset.exists_mem_eq_inf g.coeff.support
    (by rw [Finsupp.support_nonempty_iff]; simpa using hg0)
    (fun m => ((p m v : ℤ) : WithTop ℤ))
  have hI' : g.infDegree (fun m => ((p m v : ℤ) : WithTop ℤ)) = ((p μ0 v : ℤ) : WithTop ℤ) := hI
  rw [hI'] at hφ
  have hle : ((p μ0 v : ℤ) : WithTop ℤ) ≤ f.infDegree (fun m => ((p m v : ℤ) : WithTop ℤ)) := by
    generalize f.infDegree (fun m => ((p m v : ℤ) : WithTop ℤ)) = a at hφ ⊢
    induction a using WithTop.recTopCoe with
    | top => exact le_top
    | coe a =>
      norm_cast at hφ ⊢
      omega
  refine ⟨μ0, hμ0, fun μ hμ => ?_⟩
  rcases hμ with hμ | hμ
  · have := le_trans hle (Finset.inf_le (f := fun m => ((p m v : ℤ) : WithTop ℤ))
      (Finsupp.mem_support_iff.2 hμ))
    exact_mod_cast this
  · have := Finset.inf_le (f := fun m => ((p m v : ℤ) : WithTop ℤ)) (Finsupp.mem_support_iff.2 hμ)
    change g.infDegree (fun m => ((p m v : ℤ) : WithTop ℤ)) ≤ _ at this
    rw [hI'] at this
    exact_mod_cast this

private lemma eventually_nonneg_aux [Module.Free ℤ N]
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    {m' : M} (hm' : m' ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hset : (ρ : Set (𝕜 ⊗[ℤ] N)) =
      (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m') = 0})
    (x₀ : M) (S : Finset M) {T : Set N} (hT : T.Finite)
    (hTρ : ∀ v' ∈ T, ∃ ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ' σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
      ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'}) :
    ∀ᶠ c : ℕ in Filter.atTop, ∀ v' ∈ T, ∀ μ ∈ S, v' ≠ v → 0 ≤ p (x₀ + c • m' + μ) v' := by
  classical
  rw [Filter.eventually_all_finite hT]
  intro v' hv'T
  rw [Filter.eventually_all_finset]
  intro μ _
  by_cases hvv : v' = v
  · exact Filter.Eventually.of_forall fun c hne => absurd hvv hne
  · obtain ⟨ρ', hρ', h1, h2⟩ := hTρ v' hv'T
    have hpos := pos_of_ne_aux p hv hm' hset hρ' h1 h2 hvv
    filter_upwards [Filter.eventually_ge_atTop (p (x₀ + μ) v').natAbs] with c hc _
    have e : p (x₀ + c • m' + μ) v' = p (x₀ + μ) v' + (c : ℤ) * p m' v' := by
      simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      ring
    rw [e]
    have : (c : ℤ) ≤ (c : ℤ) * p m' v' := by nlinarith
    omega

private lemma mem_toricMonoid_of_pairing_aux [Module.Free ℤ N] [Module.Finite ℤ N]
    [p.IsPerfPair] [Module.Finite ℤ M] (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {m : M}
    (h : ∀ ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ' σ → ∀ v' : N,
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') →
      ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} → 0 ≤ p m v') :
    m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
  have hdesc := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
  rw [← SetLike.mem_coe, hdesc]
  intro ρ' hρ' v' hl hh
  exact h ρ' hρ' v' hl hh

private lemma exists_fraction_aux (hρ : PointedCone.IsRayOf p ρ σ)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) {k : Type*} [CommRing k]
    [IsDomain k] {K : Type*} [Field K] [Algebra (AddMonoidAlgebra k M) K]
    [IsFractionRing (AddMonoidAlgebra k M) K] (f g : AddMonoidAlgebra k M) (x μ0 : M)
    (hμ0 : μ0 ∈ g.coeff.support) (hx0 : p (x + μ0) v = 0)
    (hP : ∀ μ, (f.coeff μ ≠ 0 ∨ g.coeff μ ≠ 0) →
      x + μ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
    ∃ a s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      s ∉ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
      algebraMap (AddMonoidAlgebra k M) K f / algebraMap (AddMonoidAlgebra k M) K g =
        algebraMap _ K a * (algebraMap _ K s)⁻¹ := by
  classical
  set t : AddMonoidAlgebra k M := AddMonoidAlgebra.single x (1 : k) with ht
  have hfS : t * f ∈ supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
    refine mem_supportedSubalgebra_aux _ _ (fun m hm => ?_)
    obtain ⟨μ, hμ, rfl⟩ := exists_of_coeff_shift_aux x f hm
    exact hP μ (Or.inl hμ)
  have hgS : t * g ∈ supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
    refine mem_supportedSubalgebra_aux _ _ (fun m hm => ?_)
    obtain ⟨μ, hμ, rfl⟩ := exists_of_coeff_shift_aux x g hm
    exact hP μ (Or.inr hμ)
  have ht0 : (algebraMap (AddMonoidAlgebra k M) K) t ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective (AddMonoidAlgebra k M) K)).2 ?_
    intro h0
    have := congrArg (fun F : AddMonoidAlgebra k M => F.coeff x) h0
    simp [ht, AddMonoidAlgebra.coeff_single_apply] at this
  refine ⟨⟨t * f, hfS⟩, ⟨t * g, hgS⟩, ?_, ?_⟩
  · rw [mem_orbitIdeal_iff_aux p hρ hρv]
    intro hall
    have h1 : ((⟨t * g, hgS⟩ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
        AddMonoidAlgebra k M).coeff (x + μ0) ≠ 0 := by
      show (t * g).coeff (x + μ0) ≠ 0
      rw [ht, coeff_shift_aux]
      exact Finsupp.mem_support_iff.1 hμ0
    exact hall _ h1 hx0
  · show _ = algebraMap (AddMonoidAlgebra k M) K (t * f) *
      (algebraMap (AddMonoidAlgebra k M) K (t * g))⁻¹
    rw [map_mul, map_mul, ← div_eq_mul_inv, mul_div_mul_left _ _ ht0]

private lemma supset_aux [Module.Free ℤ N] [Module.Finite ℤ N] [p.IsPerfPair]
    (hσ : PointedCone.IsRationalPolyhedral σ) (hρ : PointedCone.IsRayOf p ρ σ)
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    (k : Type*) [CommRing k] [IsDomain k] (K : Type*) [Field K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K] :
    {φ : K | 0 ≤ monomialValuation k p v φ} ⊆
      {φ : K | ∃ a s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        s ∉ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
        φ = algebraMap _ K a * (algebraMap _ K s)⁻¹} := by
  classical
  intro φ hφ
  have hσs := salient_aux p hρ hρv
  obtain ⟨m₁, hm₁⟩ := exists_pairing_eq_one_aux p hρ hv hρv
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  obtain ⟨Φ, hΦ, hfaces⟩ := hσ.exists_finset_isExposedFaceOf_eq p
  obtain ⟨m', hm'Φ, hset⟩ := hfaces ρ hρ.1
  have hm' : m' ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := hΦ hm'Φ
  have hm'v := pairing_eq_zero_aux p hρv hset
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (AddMonoidAlgebra k M) φ
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hφ' : 0 ≤ monomialValuation k p v
      (algebraMap (AddMonoidAlgebra k M) K f / algebraMap (AddMonoidAlgebra k M) K g) := hφ
  obtain ⟨μ0, hμ0, hmin⟩ := exists_min_pairing_aux p f g hg0 hφ'
  set x₀ : M := (-p μ0 v) • m₁ with hx₀
  obtain ⟨c, hc⟩ := (eventually_nonneg_aux p hv hm' hset x₀
    (g.coeff.support ∪ f.coeff.support) (finite_primitive_generators_aux p hσ hσs)
    fun _ h => h).exists
  set x : M := x₀ + c • m' with hx
  have hxv : ∀ μ, p (x + μ) v = p μ v - p μ0 v := by
    intro μ
    simp only [hx, hx₀, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      map_zsmul, hm₁, hm'v]
    simp
    ring
  have hPmem : ∀ μ, (f.coeff μ ≠ 0 ∨ g.coeff μ ≠ 0) →
      x + μ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
    intro μ hμ
    refine mem_toricMonoid_of_pairing_aux p hσ hσs fun ρ' hρ' v' hl hh => ?_
    by_cases hvv : v' = v
    · rw [hvv, hxv]
      have : p μ0 v ≤ p μ v := hmin μ hμ
      omega
    · refine hc v' ⟨ρ', hρ', hl, hh⟩ μ ?_ hvv
      rcases hμ with h | h
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h)
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h)
  exact exists_fraction_aux p hρ hρv f g x μ0 hμ0 (by rw [hxv]; omega) hPmem

end ray

/-- Let `ρ` be a ray of a rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, with primitive generator
`v ∈ N`. Inside a fraction field `K` of `k[M]`, the localization `k[P_σ]_{𝔭_ρ}` of the semigroup
algebra at the orbit ideal of `ρ` is the valuation ring `𝒪_{v_ρ} = {φ | 0 ≤ v_ρ(φ)}` of the
monomial valuation `v_ρ`. -/
@[mmp "lem_tsr_toric_divisor_local_ring"]
public theorem PointedCone.IsRayOf.localization_eq_setOf_monomialValuation_nonneg
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v})
    (k : Type*) [CommRing k] [IsDomain k] (K : Type*) [Field K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K] :
    {φ : K | ∃ a s : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        s ∉ orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ∧
        φ = algebraMap _ K a * (algebraMap _ K s)⁻¹} =
      {φ : K | 0 ≤ monomialValuation k p v φ} :=
  Set.Subset.antisymm (subset_aux p hρ hρv k K) (supset_aux p hσ hρ hv hρv k K)

end MMP

end
