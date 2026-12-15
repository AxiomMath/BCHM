module
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Height

/-!
# The base set of a weakly semistable cone

Let `M` and `N` be lattices with a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, let `𝕜` be an ordered
commutative ring, `ι` an index type, `σ ⊆ 𝕜 ⊗[ℤ] N` a pointed cone and `φ : N →ₗ[ℤ] (ι → ℤ)` a
homomorphism. The *base set* of `(σ, φ)` is `B_σ = {m ∈ P_σ : μ(m) = 0}`, where `P_σ = σ^∨ ∩ M` is
the monoid of lattice points of the dual cone (`toricMonoid`) and `μ : M → (ι → ℤ)` is the height
of `(σ, φ)` (`PointedCone.height`). It is of interest when `(σ, φ)` is a weakly semistable cone
(`PointedCone.IsWeaklySemistable`).

## Main definitions

* `PointedCone.baseSet`: the base set `B_σ ⊆ M` of `(σ, φ)`.

## Implementation notes

The base set is a set, not a submonoid: for a weakly semistable cone the height is superadditive
on `P_σ` but not additive, so the sum of two elements of `B_σ` can have nonzero height. Like
`PointedCone.height`, the definition does not assume that `(σ, φ)` is weakly semistable.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, arXiv:alg-geom/9707012.
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- The *base set* of a pointed cone `σ ⊆ 𝕜 ⊗[ℤ] N` with respect to a homomorphism
`φ : N →ₗ[ℤ] (ι → ℤ)` and a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`: the set `B_σ = {m ∈ P_σ : μ(m) = 0}`
of those lattice points `m` of the dual cone `P_σ = σ^∨ ∩ M` whose height `μ(m) ∈ ι → ℤ` with
respect to `(σ, φ)` vanishes. -/
@[mmp "def_tsr_ws_base_set"]
public def PointedCone.baseSet {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) :
    Set M :=
  {m | m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧ PointedCone.height p σ φ m = 0}

/-- `m` lies in the base set iff it is a lattice point of the dual cone of height zero. -/
@[simp]
public theorem PointedCone.mem_baseSet_iff {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    {m : M} :
    m ∈ PointedCone.baseSet p σ φ ↔
      m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧ PointedCone.height p σ φ m = 0 :=
  Iff.rfl

end MMP

end
