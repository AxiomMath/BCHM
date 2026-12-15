module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.DualFullDimensional

/-!
# A lattice point of the dual cone positive on every ray generator

Let `N` be a lattice with dual lattice `M`, and let `σ ⊆ N_ℝ` be a cone, that is a strictly
convex rational polyhedral cone. There is a lattice point `m₀ ∈ P_σ = σ^∨ ∩ M` with
`⟨m₀, v_ρ⟩ ≥ 1` for the primitive generator `v_ρ` of every ray `ρ ∈ σ(1)`. Indeed, write
`σ^∨ = cone(m₁, …, m_r)` with `m_j ∈ M` and put `m₀ = ∑ m_j`. Each `⟨m_j, v_ρ⟩` is a nonnegative
integer; if all of them vanished, `v_ρ` would vanish on the span of `σ^∨`, which is all of `M_ℝ`,
so `v_ρ = 0`, which is impossible for a ray.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator`: for a salient
  rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` there is `m₀ ∈ toricMonoid 𝕜 p σ` with `1 ≤ p m₀ v`
  whenever `v ∈ N` generates a ray of `σ`.

## Implementation notes

The lattice `N` and its dual lattice `M` are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank, and `N_ℝ` is generalized to `𝕜 ⊗[ℤ] N`
for a linearly ordered field `𝕜`. The pairing `⟨m₀, v⟩` of lattice points is the integer
`p m₀ v`.

The conclusion is asked for every `v ∈ N` with `ρ = 𝕜_{≥0} (1 ⊗ v)`, without requiring the
lattice points of `ρ` to be the multiples of `v`. This is no stronger in substance: such a `v`
is a positive multiple of the primitive generator `v_ρ`, and the proof only uses that `1 ⊗ v` is
a nonzero element of `σ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

/-- For a strictly convex rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, with `M` and `N` dual lattices
via a perfect pairing `p`, there is a lattice point `m₀` of the dual cone with `⟨m₀, v⟩ ≥ 1` for
every lattice point `v` generating a ray of `σ`; in particular `⟨m₀, v_ρ⟩ ≥ 1` for the primitive
generator `v_ρ` of every ray `ρ ∈ σ(1)`. -/
@[mmp "lem_tsr_interior_monomial"]
public theorem PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    ∃ m₀ ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)),
      ∀ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ →
        ∀ v : N, ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v := by
  classical
  have hbij := LinearMap.IsPerfPair.bijective_left p
  haveI : Module.Finite ℤ M := Module.Finite.equiv (LinearEquiv.ofBijective p hbij).symm
  obtain ⟨S, hS⟩ := MMP.PointedCone.IsRationalPolyhedral.dualConeBaseChange hσ p.flip
  have hmemS : ∀ s ∈ S, ((1 : 𝕜) ⊗ₜ[ℤ] s) ∈
      MMP.dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[ℤ] N)) := by
    intro s hs
    rw [hS]
    exact Submodule.subset_span ⟨s, hs, rfl⟩
  refine ⟨∑ s ∈ S, s, ?_, ?_⟩
  · show ((1 : 𝕜) ⊗ₜ[ℤ] (∑ s ∈ S, s)) ∈ MMP.dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[ℤ] N))
    rw [TensorProduct.tmul_sum]
    exact Submodule.sum_mem _ fun s hs => hmemS s hs
  intro ρ hρ v hρv
  obtain ⟨m, -, hm⟩ := hρ.1
  have hvρ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ ρ := by
    rw [hρv]; exact Submodule.subset_span rfl
  have hvσ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ σ := by
    have : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := hvρ
    rw [hm] at this
    exact this.1
  have hpair : ∀ s : M, pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] s)
      = ((p s v : ℤ) : 𝕜) := by
    intro s
    simp
  have hnn : ∀ s ∈ S, 0 ≤ p s v := by
    intro s hs
    have := hmemS s hs
    rw [PointedCone.mem_dual] at this
    have h2 := this hvσ
    have h3 : (0 : 𝕜) ≤ ((p s v : ℤ) : 𝕜) := by
      rw [← hpair]; exact h2
    exact_mod_cast h3
  have hsum : p (∑ s ∈ S, s) v = ∑ s ∈ S, p s v := by
    simp [map_sum]
  by_contra hlt
  have h0 : ∑ s ∈ S, p s v = 0 := by
    have : 0 ≤ ∑ s ∈ S, p s v := Finset.sum_nonneg hnn
    rw [hsum] at hlt
    omega
  have hz : ∀ s ∈ S, p s v = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  have hspan := MMP.PointedCone.span_dualConeBaseChange_eq_top p hσ hσs
  have hker : Submodule.span 𝕜
      (MMP.dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] M)) ≤
      LinearMap.ker (pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v)) := by
    rw [Submodule.span_le]
    intro x hx
    rw [hS] at hx
    have hx' : x ∈ (PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S : Set M)) :
        Submodule _ _) := hx
    refine Submodule.span_induction (p := fun x _ =>
      pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) x = 0) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨s, hs, rfl⟩
      rw [hpair, hz s hs]; simp
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      show pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((a : 𝕜) • x) = 0
      rw [map_smul, hx, smul_zero]
  have hv0 : v = 0 := by
    have hall : ∀ s : M, p s v = 0 := by
      intro s
      have h1 : ((1 : 𝕜) ⊗ₜ[ℤ] s) ∈ Submodule.span 𝕜
          (MMP.dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] M)) := by
        rw [hspan]; trivial
      have h2 := hker h1
      rw [LinearMap.mem_ker, hpair] at h2
      exact_mod_cast h2
    have hinj := (LinearMap.IsPerfPair.bijective_right p).1
    apply hinj
    ext s
    simpa using hall s
  subst hv0
  have hρ0 : ∀ y ∈ ρ, y = 0 := by
    intro y hy
    rw [hρv] at hy
    obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.1 hy
    rw [← hr]; simp
  have hbot : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    intro y hy
    exact hρ0 y hy
  have := hρ.2
  rw [hbot] at this
  simp at this

end MMP

end
