module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
Helpers of card `lem_bcv_poly_weak_local_package`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_poly_weak_local_package` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_poly_weak_local_package

open CategoryTheory AlgebraicGeometry
open scoped Pointwise
open MMP.Mori MMP.Flips




section Aux


/-- A klt pair is log canonical. -/
theorem isLogCanonical_of_klt_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (h : IsKawamataLogTerminal sX n K D) : IsLogCanonical sX n K D := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun F hF a ha => ?_⟩
  have := h.2.2.2 F hF _ ⟨a, ha, rfl⟩
  linarith







/-- `0` is `ℝ`-Cartier. -/
theorem isCartierCombination_zero_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
theorem isCartierCombination_add_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]


open Classical in

open Classical in

/-- Differences of points of `P` are small combinations of a fixed finite family of vectors lying
in the span of the differences. -/
theorem exists_basis_coords {r : ℕ} (P : Set (Fin r → ℝ)) :
    ∃ (m : ℕ) (b : Fin m → (Fin r → ℝ)),
      (∀ k, b k ∈ Submodule.span ℝ {z | ∃ y ∈ P, ∃ y' ∈ P, z = y - y'}) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ P, ∀ x ∈ P, dist y x < ε →
        ∃ σ : Fin m → ℝ, (∀ k, |σ k| < δ) ∧ y - x = ∑ k, σ k • b k := by
  set W : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ {z | ∃ y ∈ P, ∃ y' ∈ P, z = y - y'}
  let bs := Module.finBasis ℝ W
  refine ⟨Module.finrank ℝ W, fun k => (bs k : Fin r → ℝ), fun k => (bs k).2, fun δ hδ => ?_⟩
  have hcont : Continuous (bs.equivFun : W →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) δ hδ
  refine ⟨ε, hε, fun y hy x hx hyx => ?_⟩
  have hmem : y - x ∈ W := Submodule.subset_span ⟨y, hy, x, hx, rfl⟩
  refine ⟨fun k => bs.repr ⟨y - x, hmem⟩ k, fun k => ?_, ?_⟩
  · have h1 := hεδ (x := (⟨y - x, hmem⟩ : W)) (by
      rw [dist_zero_right]
      change ‖y - x‖ < ε
      rwa [← dist_eq_norm])
    rw [map_zero, dist_zero_right] at h1
    calc |bs.repr ⟨y - x, hmem⟩ k| = ‖bs.equivFun ⟨y - x, hmem⟩ k‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖bs.equivFun ⟨y - x, hmem⟩‖ := norm_le_pi_norm _ k
      _ < δ := h1
  · have h2 := congrArg Subtype.val (bs.sum_repr ⟨y - x, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm


end Aux

end Helpers_lem_bcv_poly_weak_local_package
