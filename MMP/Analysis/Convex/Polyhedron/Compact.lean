module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Order.Lattice
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope

/-!
# Closed conditions cut compact subsets of a polytope of divisors

Let `v₀, v₁, …, vₘ` be finitely many `ℝ`-divisors, `𝒞 = conv(v₀, …, vₘ)`, and
`α : ℝ^m → WDiv_ℝ(X)`, `α(t) = v₀ + ∑ᵢ tᵢ (vᵢ - v₀)`, the affine parametrisation of the affine hull
of the `vᵢ`. If `𝓕 ⊆ 𝒞` is a subset whose preimage `α⁻¹(𝓕)` is closed in `ℝ^m`, then `𝓕` is
compact. Indeed `𝒞 = α(Σ)` for the compact simplex `Σ = {t : tᵢ ≥ 0, ∑ᵢ tᵢ ≤ 1}`, so
`𝓕 = α(Σ ∩ α⁻¹(𝓕))` is the continuous image of a compact set. Taking `𝓕 = 𝒞` shows that a
rational polytope of divisors, written as the convex hull of finitely many of its points, is
compact.

## Main results

* `isCompact_image_coeFn_of_subset_convexHull`: a subset of the convex hull of `v₀` and finitely
  many `vᵢ` whose preimage under `t ↦ v₀ + ∑ᵢ tᵢ • (vᵢ - v₀)` is closed is compact.

## Implementation notes

An `ℝ`-divisor is a finitely supported function `PrimeDivisor X →₀ ℝ`, and
`isCompact_image_coeFn_of_subset_convexHull` is stated for finitely supported functions `ι →₀ ℝ` on
an arbitrary type `ι`. Compactness is taken for the topology of coefficientwise convergence, that
is, for the product topology on `ι → ℝ` applied to the coefficient functions. All divisors in the
hull are supported on the finite set `𝒫` of components of the `vᵢ`, and on functions supported on
`𝒫` this topology is the norm topology of the finite-dimensional space `WDiv_ℝ(𝒫) ≅ ℝ^𝒫`, so
compactness in either topology is the same.

In [BCHM, Section 7] the compactness of `𝓕` is stated for a nonempty rational polytope `𝒞` of
`ℝ`-divisors on a normal variety `X`, with vertices `v₀, …, vₘ`. Here `v₀` is a distinguished point
and the remaining points form a family `v : κ → ι →₀ ℝ` over any finite index type `κ` (take
`κ = Fin m`). Neither rationality, nonemptiness nor normality is assumed: only the description
`𝒞 = conv(v₀, …, vₘ)` is used, and it is the hypothesis `hF` of
`isCompact_image_coeFn_of_subset_convexHull`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Section 7
-/

namespace MMP

/-- The simplex `{t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}` in `κ → ℝ` is compact. -/
public theorem isCompact_setOf_nonneg_sum_le_one {κ : Type*} [Fintype κ] :
    IsCompact {t : κ → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : κ => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed ({t : κ → ℝ | ∀ i, 0 ≤ t i} ∩ {t : κ → ℝ | ∑ i, t i ≤ 1}) := by
    refine IsClosed.inter ?_ ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  refine h1.of_isClosed_subset h2 ?_
  rintro t ⟨h0, h1⟩ i -
  refine ⟨h0 i, ?_⟩
  calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    _ ≤ 1 := h1

/-- The simplex `{t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}` in `κ → ℝ` is convex. -/
public theorem convex_setOf_nonneg_sum_le_one {κ : Type*} [Fintype κ] :
    Convex ℝ {t : κ → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  intro s hs s' hs' a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (hs'.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hs.2, hs'.2]

/-- Let `v₀` and `v i` (`i : κ`, finite) be finitely supported real functions, for instance
`ℝ`-divisors. A subset `F` of their convex hull whose preimage under the affine parametrisation
`t ↦ v₀ + ∑ i, t i • (v i - v₀)` is closed in `κ → ℝ` is compact for the topology of
coefficientwise convergence. -/
@[mmp "lem_bfm_polytope_compact"]
public theorem isCompact_image_coeFn_of_subset_convexHull {ι κ : Type*} [Fintype κ]
    (v₀ : ι →₀ ℝ) (v : κ → ι →₀ ℝ) {F : Set (ι →₀ ℝ)}
    (hF : F ⊆ convexHull ℝ (insert v₀ (Set.range v)))
    (hclosed : IsClosed {t : κ → ℝ | v₀ + ∑ i, t i • (v i - v₀) ∈ F}) :
    IsCompact ((fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' F) := by
  classical
  set S : Set (κ → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} with hS
  set α : (κ → ℝ) → (ι →₀ ℝ) := fun t => v₀ + ∑ i, t i • (v i - v₀) with hα
  set β : (κ → ℝ) → (ι → ℝ) := fun t => ⇑v₀ + ∑ i, t i • (⇑(v i) - ⇑v₀) with hβ
  have hαβ : ∀ t, ⇑(α t) = β t := by
    intro t
    simp [hα, hβ, Finsupp.coe_finset_sum]
  have hβc : Continuous β := by
    refine continuous_pi fun j => ?_
    simp only [hβ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    fun_prop
  have hSc : IsCompact S := isCompact_setOf_nonneg_sum_le_one
  have hconv : Convex ℝ S := convex_setOf_nonneg_sum_le_one
  set L : (κ → ℝ) →ₗ[ℝ] (ι →₀ ℝ) :=
    ∑ i, (LinearMap.proj i : (κ → ℝ) →ₗ[ℝ] ℝ).smulRight (v i - v₀) with hL
  have hLα (t) : α t = v₀ + L t := by simp [hα, hL]
  have hK : Convex ℝ (α '' S) := by
    have : α '' S = (fun x => v₀ + x) '' (L '' S) := by
      rw [Set.image_image]; congr 1; funext t; exact hLα t
    rw [this]
    exact (hconv.linear_image L).translate _
  have hsub : convexHull ℝ (insert v₀ (Set.range v)) ⊆ α '' S := by
    refine convexHull_min ?_ hK
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨0, ⟨fun i => le_refl _, by simp⟩, by simp [hα]⟩
    · refine ⟨Pi.single i 1, ⟨fun j => ?_, ?_⟩, ?_⟩
      · by_cases h : j = i <;> simp [Pi.single_apply, h]
      · simp
      · simp [hα, Pi.single_apply]
  have : (fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' F = β '' (S ∩ {t | α t ∈ F}) := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsub (hF hD)
      exact ⟨t, ⟨ht, hD⟩, (hαβ t).symm⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩
      exact ⟨α t, h, hαβ t⟩
  rw [this]
  exact (hSc.inter_right hclosed).image hβc

end MMP
