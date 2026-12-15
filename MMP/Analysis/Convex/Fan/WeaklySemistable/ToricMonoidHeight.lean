module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Height
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

/-!
# The toric monoid of a weakly semistable cone via the height

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone, with `σ` a strictly convex rational polyhedral
cone, and let `μ = PointedCone.height p σ φ : M → ℤ^k` be its height,
`μ_j(m) = min {⟨m, v_ρ⟩ : ρ ∈ σ(1), φ(v_ρ) = e_j}`. Since every primitive ray generator `v_ρ` is
sent by `φ` to some `e_j`, the conditions `⟨m, v_ρ⟩ ≥ 0` for all rays `ρ` are exactly the
conditions `μ_j(m) ≥ 0` for all `j`. Hence a lattice point `m ∈ M` lies in the toric monoid
`toricMonoid 𝕜 p σ = σ^∨ ∩ M` if and only if `μ(m) ≥ 0`.

## Main results

* `PointedCone.IsWeaklySemistable.mem_toricMonoid_iff_height_nonneg`: for a weakly semistable
  cone `(σ, φ)` with `σ` salient and rational polyhedral, `m ∈ σ^∨ ∩ M ↔ 0 ≤ μ(m)`.

## Implementation notes

`N` is a finite free `ℤ`-module, `M` is paired with it by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `N_ℝ` is the base change `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`.
Strict convexity and rational polyhedrality of `σ` are not part of
`PointedCone.IsWeaklySemistable`; they are imposed by the hypotheses
`PointedCone.IsRationalPolyhedral σ` and salience of `σ`. The inequality `μ(m) ≥ 0` is the
pointwise order on `ι → ℤ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

/-- The primitive generators of the rays of `σ` whose `φ`-image is `e_j`. -/
private def genSet {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ))
    (j : ι) : Set N :=
  {v | ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)),
    PointedCone.IsRayOf p ρ σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      φ v = Pi.single j 1}

private lemma height_apply {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (m : M)
    (j : ι) : PointedCone.height p σ φ m j = sInf (p m '' genSet p σ φ j) := by
  unfold PointedCone.height genSet
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨ρ, v, h1, h2, h3, h4, h5⟩
    exact ⟨v, ⟨ρ, h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨v, ⟨ρ, h1, h2, h3, h4⟩, h5⟩
    exact ⟨ρ, v, h1, h2, h3, h4, h5⟩

private lemma genSet_finite {𝕜 M N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (j : ι) : (genSet p σ φ j).Finite := by
  have hR := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf (R := ℤ) hσ p
  refine (hR.biUnion (t := fun ρ => {v : N |
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      φ v = Pi.single j 1}) ?_).subset ?_
  · intro ρ _
    apply Set.Subsingleton.finite
    rintro v ⟨h1, h2, h3⟩ w ⟨h1', h2', h3'⟩
    have hw : (1 : 𝕜) ⊗ₜ[ℤ] w ∈ ρ := by
      rw [h2']; exact Submodule.subset_span (Set.mem_singleton _)
    have : w ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hw
    rw [h1] at this
    obtain ⟨k, hk⟩ := this
    have e : φ w = k • φ v := by rw [← hk]; simp
    rw [h3, h3'] at e
    have := congrFun e j
    simp at this
    have hk1 : k = 1 := by exact_mod_cast this.symm
    subst hk1
    simpa using hk
  · rintro v ⟨ρ, h1, h2, h3, h4⟩
    exact Set.mem_biUnion h1 ⟨h2, h3, h4⟩

/-- Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral.
Then a lattice point `m ∈ M` lies in the toric monoid `toricMonoid 𝕜 p σ = σ^∨ ∩ M` if and only if
its height `PointedCone.height p σ φ m` is nonnegative in every coordinate. -/
@[mmp "lem_tsr_ws_monoid_height"]
public theorem PointedCone.IsWeaklySemistable.mem_toricMonoid_iff_height_nonneg
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m : M} :
    m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ↔ 0 ≤ PointedCone.height p σ φ m := by
  have h := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
  have hmem : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ↔
      ∀ ρ, PointedCone.IsRayOf p ρ σ → ∀ v : N,
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) →
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 0 ≤ p m v := by
    rw [← SetLike.mem_coe, h]; rfl
  rw [hmem]
  constructor
  · intro hm j
    rw [height_apply]
    rcases (p m '' genSet p σ φ j).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · refine le_csInf hne ?_
      rintro b ⟨v, ⟨ρ, h1, h2, h3, h4⟩, rfl⟩
      exact hm ρ h1 v h2 h3
  · intro hmu ρ hρ v h2 h3
    obtain ⟨j, hj⟩ := hws.2 ρ hρ v h2 h3
    have h0 := hmu j
    rw [Pi.zero_apply, height_apply] at h0
    exact h0.trans (csInf_le ((genSet_finite p hσ φ j).image _).bddBelow
      ⟨v, ⟨ρ, hρ, h2, h3, hj⟩, rfl⟩)

end MMP

end
