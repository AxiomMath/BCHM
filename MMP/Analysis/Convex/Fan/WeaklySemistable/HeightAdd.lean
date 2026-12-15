module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Height
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

/-!
# The height of a weakly semistable cone shifts along `φ^*`

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone with height `μ : M → ℤ^k`, so that
`μ_j(m) = min {⟨m, v_ρ⟩ : ρ ∈ σ(1), φ(v_ρ) = e_j}`. For `a ∈ ℤ^k` the character `φ^*a ∈ M`
pairs to `⟨φ^*a, v_ρ⟩ = ⟨a, φ(v_ρ)⟩ = a_j` with every primitive ray generator `v_ρ` of
`φ`-image `e_j`. Hence every value in the minimum defining `μ_j` is shifted by `a_j`, and
`μ(m + φ^*a) = μ(m) + a`.

## Main results

* `PointedCone.IsWeaklySemistable.height_add`: for a weakly semistable cone `(σ, φ)` with `σ`
  rational polyhedral, `μ(m + m') = μ(m) + a` whenever `m'` is `φ^*a`.

## Implementation notes

The lattice `M` is paired with `N` by an arbitrary pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, so the
character `φ^*a` is any `m' : M` with `p m' v = φ v ⬝ᵥ a` for all `v : N`; for the evaluation
pairing `p = LinearMap.id` on `Module.Dual ℤ N` it is `φ.dualMap` applied to the functional
`b ↦ b ⬝ᵥ a`.

The cone `σ` is assumed rational polyhedral (`PointedCone.IsRationalPolyhedral`), so that it has
finitely many rays and the minimum defining `PointedCone.height` is attained; the weak
semistability supplies a ray over every coordinate. Strict convexity is not needed.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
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

private lemma genSet_nonempty {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (j : ι) : (genSet p σ φ j).Nonempty := by
  obtain ⟨ρ, v, h1, h2, h3, c, hc, h4⟩ := hws.1.2 j
  obtain ⟨j', h5⟩ := hws.2 ρ h1 v h2 h3
  have hj : j' = j := by
    by_contra hne
    have := congrFun (h4.symm.trans h5) j
    simp [Pi.single_apply, Ne.symm hne] at this
    omega
  subst hj
  exact ⟨v, ρ, h1, h2, h3, h5⟩

/-- **Shifting the height along `φ^*`.** Let `(σ, φ)` be a weakly semistable cone with `σ`
rational polyhedral, let `a ∈ ℤ^ι`, and let `m' ∈ M` be the character `φ^*a`, i.e.
`⟨m', v⟩ = φ(v) ⬝ a` for all `v ∈ N`. Then the height satisfies `μ(m + m') = μ(m) + a`. -/
@[mmp "lem_tsr_ws_height_shift"]
public theorem PointedCone.IsWeaklySemistable.height_add {𝕜 M N ι : Type*} [CommRing 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (m : M) (a : ι → ℤ) {m' : M}
    (hm' : ∀ v : N, p m' v = φ v ⬝ᵥ a) :
    PointedCone.height p σ φ (m + m') = PointedCone.height p σ φ m + a := by
  funext j
  rw [Pi.add_apply, height_apply, height_apply]
  have hfin := genSet_finite p hσ φ j
  have hne := genSet_nonempty hws j
  have himg : p (m + m') '' genSet p σ φ j = (· + a j) '' (p m '' genSet p σ φ j) := by
    rw [Set.image_image]
    refine Set.image_congr ?_
    intro v hv
    obtain ⟨ρ, -, -, -, h⟩ := hv
    simp [hm' v, h]
  rw [himg]
  have hS : (p m '' genSet p σ φ j).Finite := hfin.image _
  have hSne : (p m '' genSet p σ φ j).Nonempty := hne.image _
  have hS' : ((· + a j) '' (p m '' genSet p σ φ j)).Finite := hS.image _
  apply le_antisymm
  · exact csInf_le hS'.bddBelow ⟨_, hSne.csInf_mem hS, rfl⟩
  · obtain ⟨s, hs, hs'⟩ := (hSne.image _).csInf_mem hS'
    simp only at hs'
    have := csInf_le hS.bddBelow hs
    omega

end MMP

end
