module
public import MMP.Analysis.Convex.RationalCone.ProductCone
public import MMP.Analysis.Convex.RationalCone.ToricMonoid

/-!
# The monoid of a product cone

Let `p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R` and `p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R` be pairings, and pair `M₁ × M₂` with
`N₁ × N₂` by `⟨(m₁, m₂), (n₁, n₂)⟩ = p₁ m₁ n₁ + p₂ m₂ n₂`. For a pointed cone `σ`, write `P_σ` for
the monoid `toricMonoid` of lattice points that are nonnegative on `σ`. For pointed cones `σ₁` and
`σ₂`, the monoid of the product cone `PointedCone.prodBaseChange σ₁ σ₂` splits as a product:
`P_{σ₁ × σ₂} = P_{σ₁} × P_{σ₂}` inside `M₁ × M₂`. Indeed, since `0 ∈ σᵢ`, a pair `(m₁, m₂)` is
nonnegative on `σ₁ × σ₂` exactly when each `mᵢ` is nonnegative on `σᵢ`.

## Main results

* `toricMonoid_prodBaseChange`: `P_{σ₁ × σ₂} = P_{σ₁} × P_{σ₂}`.

## Implementation notes

The pairing on `(M₁ × M₂) × (N₁ × N₂)` is written
`p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +`
`p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂)`, the form Mathlib uses for sums of
bilinear maps on products, as in `QuadraticMap.polarBilin_prod`. The statement holds over any
commutative semiring `R` of scalars and any ordered commutative semiring `𝕜`, for arbitrary
pairings `pᵢ` and pointed cones `σᵢ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

private lemma pairingBaseChange_prod_flip_tmul_one {R 𝕜 M₁ M₂ N₁ N₂ : Type*} [CommSemiring R]
    [CommSemiring 𝕜] [Algebra R 𝕜]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) (m₁ : M₁) (m₂ : M₂)
    (u : 𝕜 ⊗[R] (N₁ × N₂)) :
    pairingBaseChange 𝕜 (p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
          p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂)).flip u
          ((1:𝕜) ⊗ₜ (m₁, m₂)) =
      pairingBaseChange 𝕜 p₁.flip (TensorProduct.prodRight R 𝕜 𝕜 N₁ N₂ u).1 ((1:𝕜) ⊗ₜ m₁) +
      pairingBaseChange 𝕜 p₂.flip (TensorProduct.prodRight R 𝕜 𝕜 N₁ N₂ u).2 ((1:𝕜) ⊗ₜ m₂) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a n =>
    obtain ⟨n₁, n₂⟩ := n
    simp [Algebra.smul_def]
    ring
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hx, hy]
    ring

/-- The monoid of a product cone is the product of the monoids:
`P_{σ₁ × σ₂} = P_{σ₁} × P_{σ₂}` inside `M₁ × M₂`, for the pairing
`⟨(m₁, m₂), (n₁, n₂)⟩ = p₁ m₁ n₁ + p₂ m₂ n₂`. -/
@[mmp "lem_tsr_product_monoid"]
public theorem toricMonoid_prodBaseChange {R 𝕜 M₁ M₂ N₁ N₂ : Type*} [CommSemiring R]
    [CommSemiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R)
    (σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N₁)) (σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N₂)) :
    toricMonoid 𝕜
        (p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
          p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂))
        (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[R] (N₁ × N₂))) =
      (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[R] N₁))).prod (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[R] N₂))) := by
  ext ⟨m₁, m₂⟩
  rw [AddSubmonoid.mem_prod]
  change (∀ u ∈ (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[R] (N₁ × N₂))),
      0 ≤ pairingBaseChange 𝕜 (p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
          p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂)).flip u
          ((1:𝕜) ⊗ₜ (m₁, m₂))) ↔
    (∀ u ∈ (σ₁ : Set _), 0 ≤ pairingBaseChange 𝕜 p₁.flip u ((1:𝕜) ⊗ₜ m₁)) ∧
    (∀ u ∈ (σ₂ : Set _), 0 ≤ pairingBaseChange 𝕜 p₂.flip u ((1:𝕜) ⊗ₜ m₂))
  simp only [pairingBaseChange_prod_flip_tmul_one]
  refine ⟨fun h => ⟨fun u hu => ?_, fun u hu => ?_⟩,
    fun ⟨h₁, h₂⟩ u hu => add_nonneg (h₁ _ hu.1) (h₂ _ hu.2)⟩
  · simpa using h ((TensorProduct.prodRight R 𝕜 𝕜 N₁ N₂).symm (u, 0)) (by simp [hu])
  · simpa using h ((TensorProduct.prodRight R 𝕜 𝕜 N₁ N₂).symm (0, u)) (by simp [hu])

end MMP

end
