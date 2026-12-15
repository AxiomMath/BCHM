module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
Helpers of card `lem_tsr_ak_smooth_pullback_order`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_ak_smooth_pullback_order` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_ak_smooth_pullback_order

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open IsLocalRing




section Helpers


/-- Along a local homomorphism `φ` of discrete valuation rings with `𝔪 R' = φ(𝔪 R) R'`, a nonzero
element of `R` has the same valuation after passing to the fraction rings. -/
theorem exists_pow_valuation_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [CommRing K] [CommRing K'] [Algebra R K]
    (κ : R' →+* K') (φ : R →+* R')
    (hφ : (maximalIdeal R).map φ = maximalIdeal R')
    (vK : K →*₀ ℤᵐ⁰) (vK' : K' →*₀ ℤᵐ⁰)
    (hu : ∀ a : R, IsUnit a → vK (algebraMap R K a) = 1)
    (hπ : ∀ a : R, Irreducible a → vK (algebraMap R K a) = WithZero.exp 1)
    (hu' : ∀ a : R', IsUnit a → vK' (κ a) = 1)
    (hπ' : ∀ a : R', Irreducible a → vK' (κ a) = WithZero.exp 1)
    {r : R} (hr : r ≠ 0) :
    ∃ n : ℕ, vK (algebraMap R K r) = (WithZero.exp 1) ^ n ∧
      vK' (κ (φ r)) = (WithZero.exp 1) ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  refine ⟨n, ?_, ?_⟩
  · simp only [map_mul, map_pow, hπ ϖ hϖ, hu _ u.isUnit, one_mul]
  · simp only [map_mul, map_pow, hπ' _ hϖ', hu' _ (u.isUnit.map φ), one_mul]

/-- Two valuations on `S`, pulled back from the fraction rings `K` and `K'` of discrete valuation
rings along a local homomorphism with `𝔪 R' = φ(𝔪 R) R'`, agree. -/
theorem valuation_comp_eq {R R' S K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [CommRing S]
    [CommRing K] [CommRing K'] [Algebra R K] [IsLocalization (nonZeroDivisors R) K]
    (s : R →+* S) (t : S →+* K) (ht : Function.Injective t) (hts : t.comp s = algebraMap R K)
    (ψ : S →+* K') (κ : R' →+* K') (φ : R →+* R') (hψ : ψ.comp s = κ.comp φ)
    (hφ : (maximalIdeal R).map φ = maximalIdeal R')
    (vK : K →*₀ ℤᵐ⁰) (vK' : K' →*₀ ℤᵐ⁰)
    (hu : ∀ a : R, IsUnit a → vK (algebraMap R K a) = 1)
    (hπ : ∀ a : R, Irreducible a → vK (algebraMap R K a) = WithZero.exp 1)
    (hu' : ∀ a : R', IsUnit a → vK' (κ a) = 1)
    (hπ' : ∀ a : R', Irreducible a → vK' (κ a) = WithZero.exp 1) (a : S) :
    vK' (ψ a) = vK (t a) := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨⟨r, r'⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) (t a)
  have hr' : (r' : R) ≠ 0 := nonZeroDivisors.coe_ne_zero r'
  have hunit : IsUnit (algebraMap R K (r' : R)) :=
    IsLocalization.map_units K r'
  have hta : t a ≠ 0 := fun h0 => ha (ht (by rw [h0, map_zero]))
  have hr : r ≠ 0 := by
    intro h0
    simp only [h0, map_zero] at e
    exact hta ((hunit.mul_left_eq_zero).1 e)
  obtain ⟨n, hn1, hn2⟩ := exists_pow_valuation_eq κ φ hφ vK vK' hu hπ hu' hπ' hr
  obtain ⟨m, hm1, hm2⟩ := exists_pow_valuation_eq κ φ hφ vK vK' hu hπ hu' hπ' hr'
  have e1 : a * s r' = s r := by
    apply ht
    rw [map_mul]
    have h1 : t (s r') = algebraMap R K r' := by rw [← hts]; rfl
    have h2 : t (s r) = algebraMap R K r := by rw [← hts]; rfl
    rw [h1, h2]; exact e
  have e2 : ψ a * κ (φ r') = κ (φ r) := by
    have := congrArg ψ e1
    rw [map_mul] at this
    have h3 : ψ (s r') = κ (φ r') := by rw [← RingHom.comp_apply, hψ]; rfl
    have h4 : ψ (s r) = κ (φ r) := by rw [← RingHom.comp_apply, hψ]; rfl
    rwa [h3, h4] at this
  have hne : (WithZero.exp 1 : ℤᵐ⁰) ^ m ≠ 0 := pow_ne_zero _ (WithZero.exp_ne_zero)
  apply mul_right_cancel₀ hne
  have f1 := congrArg vK' e2
  have f2 := congrArg vK e
  rw [map_mul, hm2, hn2] at f1
  rw [map_mul, hm1, hn1] at f2
  rw [f1, f2]


end Helpers

end Helpers_lem_tsr_ak_smooth_pullback_order
