module
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.Analysis.Convex.RationalCone.FaceLatticeFunctionals
public import MMP.RingTheory.MonoidAlgebra.OrbitProjectionRingHom
public import MMP.RingTheory.MonoidAlgebra.OrbitProjectionKernel

/-!
# Distinct rays give distinct toric divisors

Let `σ ⊆ N_ℝ` be a rational polyhedral cone with affine toric variety `X_σ = Spec k[P_σ]`, and
let `ρ ≠ ρ'` be two rays of `σ`. Then the toric divisors `D_ρ = V(𝔭_{σ,ρ})` and
`D_{ρ'} = V(𝔭_{σ,ρ'})` are different. Indeed, write `ρ = σ ∩ m^⊥` with `m ∈ P_σ`. Then
`χ^m ∉ 𝔭_{σ,ρ}`, while `⟨m, u⟩ ≠ 0` for some `u ∈ ρ'` (otherwise `ρ' ⊆ ρ`, which forces
`ρ' = ρ` for two rays), so `χ^m ∈ 𝔭_{σ,ρ'}`. A prime containing `𝔭_{σ,ρ}` but not `χ^m` is a
point of `D_ρ` outside `D_{ρ'}`.

## Main results

* `PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor`: for distinct rays `ρ ≠ ρ'`
  of a rational polyhedral cone `σ`, the ideal sheaves `toricDivisor k 𝕜 p σ ρ` and
  `toricDivisor k 𝕜 p σ ρ'` differ.

## Implementation notes

[CLS11] and [Ful93] work over `ℂ` with `N_ℝ = ℝ ⊗[ℤ] N` for a lattice `N` and its dual lattice `M`.
Here the coefficient ring `k` is any nontrivial commutative ring, the scalars are any linearly
ordered field `𝕜`, the pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` is arbitrary, and `M` is only assumed
finitely generated, which is what is needed to cut out the ray `ρ` by a lattice point `m ∈ P_σ`.
Strict convexity of `σ` is not needed. Nontriviality of `k` cannot be dropped: for `k` trivial,
`X_σ` is empty and all its ideal sheaves coincide. The divisor `D_ρ` is recorded by its ideal
sheaf, so `toricDivisor_ne_toricDivisor` asserts an inequality of ideal sheaves on `X_σ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

private theorem exists_prime_orbitIdeal_le_not_mem
    {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommMonoid N]
    [Module R N] (k : Type*) [CommRing k] [Nontrivial k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    {σ F : Set (A ⊗[R] N)} (hF : F ⊆ σ) {m : M} (hm : m ∈ toricMonoid A p σ)
    (hm0 : ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0) :
    ∃ q : PrimeSpectrum (supportedSubalgebra k (toricMonoid A p σ)),
      orbitIdeal k A p σ F ≤ q.asIdeal ∧
      ∀ χ : supportedSubalgebra k (toricMonoid A p σ),
        (χ : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1 → χ ∉ q.asIdeal := by
  classical
  obtain ⟨h1, hmul⟩ := orbitProjection_map_one_and_map_mul k A p hF
  let φ : supportedSubalgebra k (toricMonoid A p σ) →+* AddMonoidAlgebra k M :=
    { toFun := orbitProjection k A p σ F
      map_one' := h1
      map_mul' := hmul
      map_zero' := map_zero _
      map_add' := map_add _ }
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (AddMonoidAlgebra k M)
  haveI := h𝔪.isPrime
  refine ⟨⟨Ideal.comap φ 𝔪, Ideal.comap_isPrime φ 𝔪⟩, ?_, ?_⟩
  · intro x hx
    have hker : x ∈ LinearMap.ker (orbitProjection k A p σ F) := by
      rw [ker_orbitProjection k A p hF]
      exact hx
    have : φ x = 0 := hker
    show φ x ∈ 𝔪
    rw [this]
    exact zero_mem _
  · intro χ hχ hmem
    have hφ : φ χ = AddMonoidAlgebra.single m 1 := by
      have e : χ = ⟨AddMonoidAlgebra.single m (1 : k), by
          rw [← hχ]; exact χ.2⟩ := Subtype.ext hχ
      rw [e]
      change orbitProjection k A p σ F _ = _
      rw [orbitProjection, LinearMap.comp_apply]
      have := (AddMonoidAlgebra.basis M k).constr_basis k
        (fun m => open Classical in if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
          AddMonoidAlgebra.of' k M m else 0) m
      rw [AddMonoidAlgebra.basis_apply] at this
      simp only [AlgHom.toLinearMap_apply, Subalgebra.coe_val]
      rw [this]
      rw [if_pos hm0]
      simp [AddMonoidAlgebra.of'_apply]
    have hunit : IsUnit (AddMonoidAlgebra.single m (1 : k)) := by
      refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-m) 1) ?_
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
    have hmem' : φ χ ∈ 𝔪 := hmem
    rw [hφ] at hmem'
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' hunit)

private theorem exists_mem_ne_zero_of_ne {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {σ ρ ρ' : _root_.PointedCone 𝕜 E}
    (B B' : E →ₗ[𝕜] 𝕜) (hρ : (ρ : Set E) = (σ : Set E) ∩ {u | B u = 0})
    (hρ' : (ρ' : Set E) = (σ : Set E) ∩ {u | B' u = 0})
    (h1 : Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set E)) = 1)
    (h2 : Module.finrank 𝕜 (Submodule.span 𝕜 (ρ' : Set E)) = 1) (hne : ρ ≠ ρ') :
    ∃ u ∈ (ρ' : Set E), B u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : (ρ' : Set E) ⊆ (ρ : Set E) := by
    intro u hu
    rw [hρ]
    have hu' := hu
    rw [hρ'] at hu'
    exact ⟨hu'.1, hcon u hu⟩
  have hle : Submodule.span 𝕜 (ρ' : Set E) ≤ Submodule.span 𝕜 (ρ : Set E) :=
    Submodule.span_mono hsub
  haveI : FiniteDimensional 𝕜 (Submodule.span 𝕜 (ρ : Set E)) :=
    Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  have heq : Submodule.span 𝕜 (ρ' : Set E) = Submodule.span 𝕜 (ρ : Set E) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, h2])
  have hker : Submodule.span 𝕜 (ρ' : Set E) ≤ LinearMap.ker B' := by
    rw [Submodule.span_le]
    intro u hu
    rw [hρ'] at hu
    exact hu.2
  apply hne
  refine SetLike.coe_injective (Set.Subset.antisymm ?_ hsub)
  intro u hu
  have hu' := hu
  rw [hρ] at hu'
  rw [hρ']
  refine ⟨hu'.1, ?_⟩
  exact hker (by rw [heq]; exact Submodule.subset_span hu)

/-- Distinct rays `ρ ≠ ρ'` of a rational polyhedral cone `σ` give distinct toric divisors
`D_ρ ≠ D_{ρ'}` on the affine toric variety `X_σ`, for any nontrivial coefficient ring `k`. -/
@[mmp "lem_tsr_toric_divisor_distinct"]
public theorem PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M] (k : Type*) [CommRing k]
    [Nontrivial k] {σ ρ ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (hρ : PointedCone.IsRayOf p ρ σ) (hρ' : PointedCone.IsRayOf p ρ' σ) (hne : ρ ≠ ρ') :
    toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ≠
      toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N)) := by
  classical
  obtain ⟨Φ, hΦ, hface⟩ := hσ.exists_finset_isExposedFaceOf_eq p
  obtain ⟨m, hmΦ, hm⟩ := hface ρ hρ.1
  obtain ⟨m', hm'Φ, hm'⟩ := hface ρ' hρ'.1
  have hmP : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := hΦ hmΦ
  obtain ⟨u, hu, hu0⟩ := exists_mem_ne_zero_of_ne
    ((pairingBaseChange 𝕜 p.flip).flip ((1 : 𝕜) ⊗ₜ[ℤ] m))
    ((pairingBaseChange 𝕜 p.flip).flip ((1 : 𝕜) ⊗ₜ[ℤ] m')) hm hm' hρ.2 hρ'.2 hne
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
    rw [hm]; exact Set.inter_subset_left
  have hm0 : ∀ v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)),
      pairingBaseChange 𝕜 p.flip v ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0 := by
    intro v hv
    rw [hm] at hv
    exact hv.2
  obtain ⟨q, hq1, hq2⟩ := exists_prime_orbitIdeal_le_not_mem k 𝕜 p hF hmP hm0
  intro heq
  have hsupp := congrArg
    (fun I : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData =>
      (I.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) heq
  simp only [toricDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsupp
  have hqmem : q ∈ PrimeSpectrum.zeroLocus
      (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) :
        Set (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) :=
    PrimeSpectrum.mem_zeroLocus _ _ |>.2 hq1
  have hqmem' : q ∈ PrimeSpectrum.zeroLocus
      (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N)) :
        Set (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))) :=
    hsupp.subset hqmem
  have hχ : (⟨AddMonoidAlgebra.of' k M m, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hmP)⟩ :
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) ∈
        orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N)) :=
    Ideal.subset_span ⟨m, ⟨hmP, u, hu, hu0⟩, rfl⟩
  exact hq2 _ (by simp [AddMonoidAlgebra.of'_apply])
    ((PrimeSpectrum.mem_zeroLocus _ _).1 hqmem' hχ)

end MMP

end
