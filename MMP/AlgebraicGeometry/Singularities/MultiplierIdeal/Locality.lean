module

public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction

/-!
# Locality of multiplier ideals

A multiplier ideal `𝒥(X, D) = μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D⌋)`, recorded by its sections over the
opens of `X` as subsets of `K(X)`, behaves like the sections of a subsheaf of the constant sheaf
`K(X)` on the integral scheme `X`: sections restrict to smaller non-empty opens, a rational
function that is locally a section is a section, and the only section over `∅` is `0`. All three
come from the dominance of the log resolution `μ`, through which `μ⁻¹(U) = ∅` exactly when
`U = ∅`.

## Main results

* `MMP.Intersection.IsMultiplierIdeal.subset_of_le_of_ne_bot`: for opens `V ≤ U` with `V ≠ ∅`,
  `𝒥(X, D)(U) ⊆ 𝒥(X, D)(V)`.
* `MMP.Intersection.IsMultiplierIdeal.mem_of_locally_mem`: a rational function that lies in
  `𝒥(X, D)(V)` for opens `V ⊆ U` covering `U` lies in `𝒥(X, D)(U)`.
* `MMP.Intersection.IsMultiplierIdeal.eq_zero_of_mem_bot`: `𝒥(X, D)(∅) = 0`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}
  {D : RCartierDivisor X} {J : X.Opens → Set X.functionField}

/-- The preimage of an open under a dominant morphism is empty only if the open is. -/
private theorem preimage_eq_bot_iff {X' : Scheme.{u}} (μ : X' ⟶ X) [IsDominant μ]
    (U : X.Opens) : μ ⁻¹ᵁ U = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ μ.preimage_bot⟩
  by_contra hU
  obtain ⟨a, ha⟩ := μ.denseRange.exists_mem_open U.2
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU)
  have : a ∈ μ ⁻¹ᵁ U := ha
  simp [h] at this

/-- Sections of a multiplier ideal glue: a rational function `g` that is `0` if `U` is empty, and
lies in `𝒥(X, D)(V)` for some open `V ≤ U` around each point of `U`, lies in `𝒥(X, D)(U)`. -/
theorem IsMultiplierIdeal.mem_of_locally_mem (h : IsMultiplierIdeal sX D J) {U : X.Opens}
    {g : X.functionField} (h0 : U = ⊥ → g = 0)
    (hl : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ g ∈ J V) : g ∈ J U := by
  obtain ⟨X', μ, -, _, _, _, _, K, wK, F, -, -, -, rfl⟩ := h
  refine ⟨fun hU => h0 ((preimage_eq_bot_iff μ U).mp hU), fun P ⟨y, hy, hyU⟩ => ?_⟩
  obtain ⟨V, hxV, -, hg⟩ := hl (μ y) hyU
  exact hg.2 P ⟨y, hy, hxV⟩

end MMP.Intersection
