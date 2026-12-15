module
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLattice

/-!
# The pushout monoid of a weakly semistable cone

Let $(\sigma, \varphi : N \to \mathbb{Z}^k)$ be a weakly semistable cone
(`PointedCone.IsWeaklySemistable`) with dual lattice $M$, let $P_\sigma = \sigma^\vee \cap M$ be
its monoid of dual lattice points (`toricMonoid`), and let $h = (h_{jl})$ be a $k \times k'$ matrix
of nonnegative integers, defining $h(a)_l = \sum_j a_j h_{jl}$ for $a \in \mathbb{Z}^k$. With
$\varphi^* : \mathbb{Z}^k \to M$ the dual of $\varphi$, the pushout lattice (`pushoutLattice`) is
$$M_h = (M \oplus \mathbb{Z}^{k'}) / \{(\varphi^* a, -h(a)) : a \in \mathbb{Z}^k\},$$
and $\overline{(m, c)} \in M_h$ denotes the class of $(m, c)$. The *pushout monoid* is the
submonoid
$$P_h = \{\overline{(m, c)} : m \in P_\sigma, c \in \mathbb{N}^{k'}\} \subseteq M_h,$$
the image of $P_\sigma \times \mathbb{N}^{k'}$ under the quotient map
$M \oplus \mathbb{Z}^{k'} \to M_h$.

## Main definitions

* `pushoutMonoid`: the pushout monoid $P_h$, an additive submonoid of `pushoutLattice`.

## Implementation notes

The pairing between $M$ and $N$ is `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, $\mathbb{Z}^{k'}$ is `κ → ℤ` and
$\mathbb{N}^{k'}$ is its nonnegative orthant `AddSubmonoid.nonneg (κ → ℤ)`; the class
$\overline{(m, c)}$ is `Submodule.mkQ _ (m, c)`, so $P_h$ is the `AddSubmonoid.map` of the product
submonoid $P_\sigma \times \mathbb{N}^{k'}$. The cone $\sigma$ is generalised to an arbitrary
subset of `𝕜 ⊗[ℤ] N`, for an ordered commutative ring `𝕜`, and `pushoutMonoid` assumes neither the
weak semistability of $(\sigma, \varphi)$ nor the nonnegativity of $h$.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

@[expose] public section

namespace MMP

/-- Given a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, a subset `σ` of `𝕜 ⊗[ℤ] N`, a linear map
`φ : N →ₗ[ℤ] (ι → ℤ)` and an integer matrix `h : Matrix ι κ ℤ`, `pushoutMonoid 𝕜 p σ φ h` is the
additive submonoid of `pushoutLattice p φ h` of the classes of the pairs `(m, c)` with
`m ∈ toricMonoid 𝕜 p σ` and `0 ≤ c`, that is, the image of
`(toricMonoid 𝕜 p σ).prod (AddSubmonoid.nonneg (κ → ℤ))` under `Submodule.mkQ`. -/
@[mmp "def_tsr_ws_pushout_monoid"]
public noncomputable abbrev pushoutMonoid (𝕜 : Type*) {M N ι κ : Type*} [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    AddSubmonoid (pushoutLattice p φ h) :=
  ((toricMonoid 𝕜 p σ).prod (AddSubmonoid.nonneg (κ → ℤ))).map
    (Submodule.mkQ _ : M × (κ → ℤ) →ₗ[ℤ] pushoutLattice p φ h)

end MMP

end
