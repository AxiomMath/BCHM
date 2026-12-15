module
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial

/-!
# The toric boundary of a subcone

Let `N` be a lattice with dual lattice `M`, and let `τ ⊆ σ` be strictly convex rational polyhedral
cones in `N_ℝ = ℝ ⊗ N`, with affine toric varieties `X_σ = Spec ℂ[P_σ]` and `X_τ = Spec ℂ[P_τ]`,
where `P_σ = σ^∨ ∩ M` is the toric monoid of `σ`. The identity of `N` maps `τ` into `σ`, so it
induces the toric morphism `X_{id_N} : X_τ → X_σ`, the spectrum of the inclusion
`ℂ[P_σ] ⊆ ℂ[P_τ]`. The preimage of the toric boundary `∂X_σ` under this morphism is the toric
boundary `∂X_τ`.

Indeed, choose `m₀ ∈ P_σ` with `⟨m₀, v_ρ⟩ ≥ 1` for the primitive generator `v_ρ` of every ray
`ρ ∈ σ(1)`. Then `m₀ ∈ P_τ`, and since every ray generator of `τ` is a nonzero lattice point of
`σ`, hence a nonnegative combination of the `v_ρ` with some positive coefficient, `m₀` also pairs
to at least `1` with the ray generators of `τ`. Thus `∂X_σ = V(χ^{m₀})` and `∂X_τ = V(χ^{m₀})`,
and the comorphism of `X_{id_N}` sends `χ^{m₀}` to `χ^{m₀}`.

## Main results

* `PointedCone.IsRationalPolyhedral.preimage_toricMorphism_id_support_toricBoundary`: for rational
  polyhedral cones `τ ≤ σ` with `σ` salient, the preimage of the support of
  `toricBoundary k 𝕜 p σ` under `toricMorphism k 𝕜 LinearMap.id LinearMap.id _ _` is the support of
  `toricBoundary k 𝕜 p τ`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; the lattices are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free. Sets in `X_σ` are subsets of the underlying
space, and `∂X_σ` is the support of the ideal sheaf `toricBoundary k 𝕜 p σ`. Salience of `τ`
follows from that of `σ` and is not assumed. Salience of `σ` is needed: for the half-plane
`σ = {y ≥ 0} ⊆ ℝ²` there are no rays, so `∂X_σ` is empty, while for the ray `τ` spanned by
`(0, 1)` the boundary `∂X_τ` is a nonempty divisor.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

/-- If `m₀` pairs to at least `1` with the primitive generator of every ray of a salient rational
polyhedral cone `σ`, then it pairs to at least `1` with every nonzero lattice point of `σ`. -/
private lemma one_le_pairing_of_mem_of_ne_zero
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m₀ : M} (hm : ∀ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ →
      ∀ v : N, ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v)
    {v : N} (hv : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ σ) (hv0 : ((1 : 𝕜) ⊗ₜ[ℤ] v) ≠ 0) : 1 ≤ p m₀ v := by
  classical
  let φ : (𝕜 ⊗[ℤ] N) →ₗ[𝕜] 𝕜 :=
    (pairingBaseChange 𝕜 p.flip).flip ((1 : 𝕜) ⊗ₜ[ℤ] m₀)
  have hφ : ∀ w : N, φ ((1 : 𝕜) ⊗ₜ[ℤ] w) = ((p m₀ w : ℤ) : 𝕜) := by
    intro w; simp [φ]
  rw [PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs] at hv
  have key : ∀ x ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}), 0 ≤ φ x ∧ (φ x = 0 → x = 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, ⟨ρ, hρ, _, hρw⟩, rfl⟩ := hx
      have h1 := hm ρ hρ w hρw
      have h2 : (1 : 𝕜) ≤ ((p m₀ w : ℤ) : 𝕜) := by exact_mod_cast h1
      rw [hφ]
      exact ⟨by linarith, fun h => by linarith⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      have hx0 : φ x = 0 := le_antisymm (by linarith [hy.1]) hx.1
      have hy0 : φ y = 0 := le_antisymm (by linarith [hx.1]) hy.1
      rw [hx.2 hx0, hy.2 hy0, add_zero]
    | smul a x _ hx =>
      have ha : (0 : 𝕜) ≤ a := a.2
      have e : φ (a • x) = (a : 𝕜) * φ x := by
        change φ ((a : 𝕜) • x) = _
        rw [map_smul, smul_eq_mul]
      rw [e]
      refine ⟨mul_nonneg ha hx.1, fun h => ?_⟩
      rcases mul_eq_zero.mp h with h | h
      · have : a = 0 := Subtype.ext h
        rw [this, zero_smul]
      · simp [hx.2 h]
  obtain ⟨h0, h1⟩ := key _ hv
  have hpos : 0 < φ ((1 : 𝕜) ⊗ₜ[ℤ] v) := lt_of_le_of_ne h0 (fun h => hv0 (h1 h.symm))
  rw [hφ] at hpos
  have : (0 : ℤ) < p m₀ v := by exact_mod_cast hpos
  omega

/-- **The boundary of a subcone.** For rational polyhedral cones `τ ≤ σ` in `𝕜 ⊗[ℤ] N` with `σ`
salient, the preimage of the toric boundary `∂X_σ` under the toric morphism
`X_{id_N} : X_τ → X_σ` is the toric boundary `∂X_τ`. -/
@[mmp "lem_tsr_res2_sub_cone_boundary"]
public theorem PointedCone.IsRationalPolyhedral.preimage_toricMorphism_id_support_toricBoundary
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {τ σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτσ : τ ≤ σ) :
    (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
        (show Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) (τ : Set (𝕜 ⊗[ℤ] N))
            (σ : Set (𝕜 ⊗[ℤ] N)) from fun x hx => by
          rw [LinearMap.baseChange_id]; exact hτσ hx)).base ⁻¹'
        ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
      ((toricBoundary k 𝕜 p τ).support : Set (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) := by
  classical
  have hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := fun x hx hx0 hnx => hσs x (hτσ hx) hx0 (hτσ hnx)
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hm₀τ : m₀ ∈ toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) := fun u hu => hm₀ (hτσ hu)
  have hrayσ : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hrayτ : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ τ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v := by
    intro ρ v hρ _ h
    have hv0 : ((1 : 𝕜) ⊗ₜ[ℤ] v) ≠ 0 := by
      intro h0
      have h1 := hρ.2
      rw [h, h0] at h1
      have hb : _root_.PointedCone.hull 𝕜 ({0} : Set (𝕜 ⊗[ℤ] N)) = ⊥ :=
        Submodule.span_singleton_eq_bot.2 rfl
      rw [hb] at h1
      have hb2 : Submodule.span 𝕜 (((⊥ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
          Set (𝕜 ⊗[ℤ] N))) = ⊥ := by
        rw [Submodule.span_eq_bot]
        intro x hx
        exact hx
      rw [hb2, finrank_bot] at h1
      exact absurd h1 (by norm_num)
    have hvτ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ τ := by
      have : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ ρ := by
        rw [h]; exact _root_.PointedCone.subset_hull rfl
      obtain ⟨m, _, hmρ⟩ := hρ.1
      have h2 : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := this
      rw [hmρ] at h2
      exact h2.1
    exact one_le_pairing_of_mem_of_ne_zero p hσ hσs (fun ρ hρ v h => hm ρ hρ v h)
      (hτσ hvτ) hv0
  rw [PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) p hσ hσs hm₀
      hrayσ,
    PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) p hτ hτs hm₀τ
      hrayτ]
  refine (PrimeSpectrum.preimage_comap_zeroLocus _ _).trans ?_
  rw [Set.image_singleton]
  congr 2
  apply Subtype.ext
  simp [toricMorphism]

end MMP

end
