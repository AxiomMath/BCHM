module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.RationalCone.PrimitiveRayGenerator
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays

/-!
# Toric monoids generate their lattice as a group

For a lattice $N$ with dual lattice $M$ and a strictly convex rational polyhedral cone
$σ ⊆ N_ℝ$, every $m ∈ M$ is a difference $m = a - b$ of two elements $a, b$ of the monoid
$P_σ = σ^∨ ∩ M$; that is, $P_σ$ generates $M$ as a group.

## Main results

* `exists_mem_toricMonoid_sub_eq`: every element of $M$ is a difference of two elements of
  `toricMonoid 𝕜 p σ`.

## Implementation notes

The lattice pair $(N, M)$ is a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with $N$ free of finite
rank, and the real numbers are replaced by an arbitrary linearly ordered field `𝕜`. The base ring
is kept to be `ℤ`: over a general base ring $R$ the statement fails, e.g. for
$R = ℤ[ε] ⊆ 𝕜 = ℝ(ε)$ with $ε$ infinitesimal, $N = M = R²$ and $σ$ spanned by $(ε, 1)$,
$(ε, -1)$, no difference of elements of $P_σ$ equals $(0, 1)$. Strict convexity of $σ$ is
necessary: if $σ$ contains a line $ℝ u$, then $P_σ - P_σ$ lies in the proper sublattice
$\{m ∈ M : ⟨m, u⟩ = 0\}$ of $M$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

/-- For a strictly convex rational polyhedral cone $σ ⊆ N_ℝ$, every lattice point $m ∈ M$ is a
difference $a - b$ of two elements of the monoid $P_σ = σ^∨ ∩ M$. -/
@[mmp "lem_tsr_monoid_generates"]
public theorem exists_mem_toricMonoid_sub_eq {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (m : M) :
    ∃ a ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)), ∃ b ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)),
      a - b = m := by
  classical
  obtain ⟨m₀, hm₀, hm₀v⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hfin := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf hσ p
  have hdesc := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
  let g : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N) → N := fun ρ =>
    if h : PointedCone.IsRayOf p ρ σ then
      (PointedCone.IsRayOf.existsUnique_primitive_generator hσ hσs h).exists.choose else 0
  have hg : ∀ ρ, PointedCone.IsRayOf p ρ σ → ∀ v : N,
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) →
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → v = g ρ := by
    intro ρ hρ v h1 h2
    have hu := PointedCone.IsRayOf.existsUnique_primitive_generator hσ hσs hρ
    simp only [g, dif_pos hρ]
    exact hu.unique ⟨h1, h2⟩ hu.exists.choose_spec
  set C : ℤ := ∑ ρ ∈ hfin.toFinset, |p m (g ρ)| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨m + C.toNat • m₀, ?_, C.toNat • m₀, nsmul_mem hm₀ _, by simp⟩
  have : m + C.toNat • m₀ ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : Set M) := by
    rw [hdesc]
    intro ρ hρ v h1 h2
    have hv := hg ρ hρ v h1 h2
    have h3 := hm₀v ρ hρ v h2
    have h4 : |p m (g ρ)| ≤ C :=
      Finset.single_le_sum (f := fun ρ => |p m (g ρ)|) (fun _ _ => abs_nonneg _)
        (hfin.mem_toFinset.2 hρ)
    rw [← hv] at h4
    have h5 := neg_abs_le (p m v)
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Int.toNat_of_nonneg hC0]
    push_cast
    nlinarith
  exact this

end MMP

end
