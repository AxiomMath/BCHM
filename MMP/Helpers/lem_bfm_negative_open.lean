module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
Helpers of card `lem_bfm_negative_open`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_negative_open` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_negative_open

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open MMP.Mori MMP.Flips TopologicalSpace






/-- A linear form on a finite-dimensional space of finitely supported real functions is bounded by
the supremum of the absolute values of the coordinates. -/
theorem exists_abs_le_mul_of_linear {P : Type*} (W : Submodule ℝ (P →₀ ℝ))
    [FiniteDimensional ℝ W] (ℓ : W →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ v : W, (∀ p, |(v : P →₀ ℝ) p| ≤ ε) →
      |ℓ v| ≤ C * ε := by
  classical
  let b := Module.finBasis ℝ W
  let S : Finset P := Finset.univ.biUnion fun i => ((b i : W) : P →₀ ℝ).support
  have hS : ∀ v : W, ((v : W) : P →₀ ℝ).support ⊆ S := by
    intro v
    have h := congrArg (fun w : W => (w : P →₀ ℝ)) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Finsupp.support_finset_sum.trans
      (Finset.biUnion_mono fun i _ => Finsupp.support_smul)
  let T : W →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun p : S => (Finsupp.lapply p.1) ∘ₗ W.subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ S
    · exact congrFun hv ⟨p, hp⟩
    · simpa using fun h => hp (hS v (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hT
  let ℓ' : (S → ℝ) →ₗ[ℝ] ℝ := ℓ ∘ₗ g
  let ℓ'' : (S → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ'
  refine ⟨‖ℓ''‖, norm_nonneg _, fun ε hε v hv => ?_⟩
  have h1 : ℓ v = ℓ'' (T v) := by
    change ℓ v = ℓ (g (T v))
    rw [← LinearMap.comp_apply g T, hg]; rfl
  have h2 : ‖T v‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε).mpr fun p => ?_
    exact hv p.1
  rw [h1, ← Real.norm_eq_abs]
  exact (ℓ''.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- A function on an affine subspace which is affine along every line through two of its points
is the sum of its value at a point and a linear form on the direction. -/
theorem exists_linear_of_affine {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒦 : AffineSubspace ℝ V) (f : V → ℝ)
    (hf : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, ∀ t : ℝ, f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y)
    {Δ : V} (hΔ : Δ ∈ 𝒦) :
    ∃ ℓ : 𝒦.direction →ₗ[ℝ] ℝ, ∀ v : 𝒦.direction, f (Δ + v) = f Δ + ℓ v := by
  have hmem : ∀ v : 𝒦.direction, Δ + (v : V) ∈ 𝒦 := fun v => by
    rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction v.2 hΔ
  have hsm : ∀ (c : ℝ) (v : 𝒦.direction),
      f (Δ + c • (v : V)) = f Δ + c * (f (Δ + v) - f Δ) := fun c v => by
    have h := hf Δ hΔ (Δ + v) (hmem v) c
    have e : (1 - c) • Δ + c • (Δ + (v : V)) = Δ + c • (v : V) := by module
    rw [e] at h
    rw [h]; ring
  have hadd : ∀ v w : 𝒦.direction,
      f (Δ + ((v + w : 𝒦.direction) : V)) - f Δ =
        (f (Δ + (v : V)) - f Δ) + (f (Δ + (w : V)) - f Δ) := by
    intro v w
    have h := hf (Δ + ((2 : ℝ) • v : 𝒦.direction)) (hmem _) (Δ + ((2 : ℝ) • w : 𝒦.direction))
      (hmem _) (1 / 2)
    have e : (1 - 1 / 2 : ℝ) • (Δ + (((2 : ℝ) • v : 𝒦.direction) : V)) +
        (1 / 2 : ℝ) • (Δ + (((2 : ℝ) • w : 𝒦.direction) : V)) = Δ + ((v + w : 𝒦.direction) : V) := by
      simp only [Submodule.coe_smul, Submodule.coe_add]; module
    rw [e] at h
    have h2 := hsm 2 v
    have h3 := hsm 2 w
    simp only [Submodule.coe_smul] at h h2 h3
    linarith
  have hsmul : ∀ (c : ℝ) (v : 𝒦.direction),
      f (Δ + ((c • v : 𝒦.direction) : V)) - f Δ = c • (f (Δ + (v : V)) - f Δ) := by
    intro c v
    have := hsm c v
    simp only [Submodule.coe_smul, smul_eq_mul] at this ⊢
    linarith
  let L : 𝒦.direction →ₗ[ℝ] ℝ :=
    { toFun := fun v => f (Δ + (v : V)) - f Δ
      map_add' := hadd
      map_smul' := hsmul }
  exact ⟨L, fun v => by simp [L]⟩

/-- If `a` is a discrepancy of `F` with respect to `D` and `D' - D` is `ℝ`-Cartier, then `F` has a
discrepancy with respect to `D'`. -/
theorem exists_isDiscrepancy_of_isCartierCombination_sub {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D D' : RDivisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ} (h : IsDiscrepancy sX n K D F a)
    (hc : IsCartierCombination (D' - D)) : ∃ a' : ℝ, IsDiscrepancy sX n K D' F a' := by
  obtain ⟨-, -, hF, E, ω, m₀, r₀, L₀, hE, -, hw⟩ := id h
  obtain ⟨m, r, L, hL, hsum⟩ := hc
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum hL hsum hw.1 hF hE
  exact ⟨_, IsDiscrepancy.sub_of_isMultiplicityAlong h hμ⟩


end Helpers_lem_bfm_negative_open
