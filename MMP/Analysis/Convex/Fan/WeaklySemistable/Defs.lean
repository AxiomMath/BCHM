module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Vertical

/-!
# Weakly semistable cones

Let $N$ be a lattice, $N_ℝ = ℝ ⊗ N$, $σ ⊆ N_ℝ$ a cone and $φ : N → ℤ^k$ a homomorphism. The
pair $(σ, φ)$ is a *weakly semistable cone* if it is vertical (`PointedCone.IsVertical`) and $φ$
sends the primitive generator $v_ρ$ of every ray $ρ$ of $σ$ to a standard basis vector,
$φ(v_ρ) = e_{j(ρ)}$. Since verticality gives $φ(v_ρ) = m_ρ e_{j(ρ)}$ with an integer $m_ρ > 0$,
this says that $m_ρ = 1$ for every ray $ρ$ of $σ$.

## Main definitions

* `PointedCone.IsWeaklySemistable`: the pair $(σ, φ)$ is vertical (`PointedCone.IsVertical`) and
  $φ$ sends the primitive generator of every ray of $σ$ to a standard basis vector.

## Implementation notes

The conventions are those of `PointedCone.IsVertical`: the coordinates are indexed by a type $ι$,
the basis vector $e_j$ is given by `Pi.single`, rays are the cones satisfying
`PointedCone.IsRayOf`, and a lattice vector $v$ is the primitive generator of a ray $ρ$ when the
lattice points of $ρ$ are the multiples $k v$ with $k ∈ ℕ$ and $ρ$ is the conic hull of $1 ⊗ v$.
The condition on rays implies the ray clause of `PointedCone.IsVertical`, so of that predicate only
its second clause, the surjectivity onto coordinates, carries additional information.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- The pair $(σ, φ)$ of a pointed cone `σ` in `𝕜 ⊗[ℤ] N` and a homomorphism `φ : N →ₗ[ℤ] (ι → ℤ)`
is a *weakly semistable cone* (with respect to a pairing `p` defining faces) if it is vertical
(`PointedCone.IsVertical`) and the primitive generator $v_ρ$ of every ray $ρ$ of `σ` satisfies
$φ(v_ρ) = e_{j(ρ)}$ for some coordinate $j(ρ)$, with $e_j$ the $j$-th standard basis vector. -/
@[mmp "def_tsr_ws_cone"]
public def PointedCone.IsWeaklySemistable {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) :
    Prop :=
  PointedCone.IsVertical p σ φ ∧
    ∀ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ → ∀ v : N,
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} →
      ∃ j : ι, φ v = Pi.single j 1

end MMP

end
