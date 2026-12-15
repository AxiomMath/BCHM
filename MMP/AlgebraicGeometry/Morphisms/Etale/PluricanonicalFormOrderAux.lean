module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
Helpers of card `lem_tsr_etale_canonical`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_etale_canonical` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_etale_canonical

universe u

open AlgebraicGeometry CategoryTheory
open IsLocalRing TopologicalSpace





/-- Along a local homomorphism of discrete valuation rings with `𝔪_R R' = 𝔪_{R'}`, the order of
vanishing is preserved: a uniformizer maps to a uniformizer. -/
theorem ordFrac_map_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') (hφ : (maximalIdeal R).map φ = maximalIdeal R') (ψ : K →+* K')
    (hψ : ∀ a, ψ (algebraMap R K a) = algebraMap R' K' (φ a)) (x : K) :
    Ring.ordFrac R' (ψ x) = Ring.ordFrac R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  have key : ∀ a : R, a ≠ 0 → Ring.ordFrac R' (algebraMap R' K' (φ a)) =
      Ring.ordFrac R (algebraMap R K a) := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible hϖ',
      Ring.ordFrac_of_isUnit (u.isUnit), Ring.ordFrac_of_isUnit (u.isUnit.map φ)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · simp [ha]
  rw [map_div₀, map_div₀, map_div₀, hψ, hψ, key a ha, key b (nonZeroDivisors.ne_zero hb)]

/-- The local ring at a point of codimension one of a normal locally Noetherian integral scheme is
a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_coheight {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {z : X} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have h5 : IsNoetherianRing (X.presheaf.stalk z) ∧ IsLocalRing (X.presheaf.stalk z) ∧
      IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk z) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal z, by
      rw [ringKrullDim_stalk_eq_coheight, hz]; rfl⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae (X.presheaf.stalk z)).out 5 1).mp h5
  exact h



section TopForms

variable {k A A' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']

/-- For a formally unramified `A → A'`, the image of `Ω_{A/k}` spans `Ω_{A'/k}` over `A'`. -/
theorem span_range_kaehlerDifferential_map_eq_top [Algebra.FormallyUnramified A A'] :
    Submodule.span A' (Set.range (KaehlerDifferential.map k k A A')) = ⊤ := by
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k A A') := by
    rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hsurj (KaehlerDifferential.D k A' x)
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ω, rfl⟩)
  | add y z hy hz =>
    rw [map_add]
    exact add_mem hy hz


end TopForms

section Transport

variable {k : Type*} [CommRing k] {d : ℕ} {m : ℤ} {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] [Algebra A' K'] [IsScalarTower k A' K'] [IsFractionRing A' K'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A K'] [IsScalarTower A A' K'] [IsScalarTower A K K'] [IsScalarTower k A K']


end Transport

end Helpers_lem_tsr_etale_canonical
