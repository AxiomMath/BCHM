module

public import Mathlib
public import MMP.Attr

/-!
Ring automorphisms and principal ideals of discrete valuation rings, used to study automorphisms of
a noetherian normal domain fixing minimal primes (`AutomorphismFixingMinimalPrimes.lean`).
-/

@[expose] public section

namespace MMP.AutomorphismFixingMinimalPrimes


/-- A local endomorphism of a discrete valuation ring maps every element into the principal
ideal it generates. -/
theorem apply_mem_span_singleton_of_isDVR {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (σ : S →+* S)
    (hσ : ∀ x ∈ IsLocalRing.maximalIdeal S, σ x ∈ IsLocalRing.maximalIdeal S) (g : S) :
    σ g ∈ Ideal.span {g} := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hg hπ
  have hmax : IsLocalRing.maximalIdeal S = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hπm : π ∈ IsLocalRing.maximalIdeal S := by
    rw [hmax]; exact Ideal.mem_span_singleton_self _
  have h1 : σ π ∈ Ideal.span {π} := hmax ▸ hσ π hπm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  rw [Ideal.mem_span_singleton']
  refine ⟨σ u * c ^ n * ↑u⁻¹, ?_⟩
  rw [map_mul, map_pow, ← hc]
  have : ((u⁻¹ : Sˣ) : S) * u = 1 := by simp
  calc σ u * c ^ n * ↑u⁻¹ * (↑u * π ^ n)
      = σ u * c ^ n * (↑u⁻¹ * ↑u) * π ^ n := by ring
    _ = σ u * (c * π) ^ n := by rw [this]; ring

theorem mem_iff_of_map_eq {R : Type*} [CommRing R] (ρ : R ≃+* R) {𝔮 : Ideal R}
    (h : 𝔮.map ρ = 𝔮) (x : R) : ρ x ∈ 𝔮 ↔ x ∈ 𝔮 := by
  have h' : 𝔮.comap ρ.symm = 𝔮 := by
    rw [← Ideal.map_comap_of_equiv ρ]; exact h
  conv_lhs => rw [← h']
  simp


end MMP.AutomorphismFixingMinimalPrimes
