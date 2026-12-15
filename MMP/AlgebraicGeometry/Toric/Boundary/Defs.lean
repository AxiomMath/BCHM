module
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs

/-!
# The toric boundary of an affine toric variety

Let $N$ be a lattice with dual lattice $M$, and let $\sigma \subseteq N_\mathbb{R}$ be a cone with
affine toric variety $X_\sigma = \operatorname{Spec} \mathbb{C}[P_\sigma]$. For each ray
$\rho \in \sigma(1)$ there is the toric divisor $D_\rho \subseteq X_\sigma$. The *toric boundary*
$\partial X_\sigma$ is the reduced closed subscheme of $X_\sigma$ whose underlying set is the
closure of $\bigcup_{\rho \in \sigma(1)} D_\rho$. Since $\sigma(1)$ is finite for a rational
polyhedral cone, this union is already closed, and $\partial X_\sigma$ is the complement of the
open torus orbit.

## Main definitions

* `toricBoundary`: the ideal sheaf of the reduced closed subscheme of the affine toric variety
  $X_\sigma$ (`affineToricVariety`) whose underlying set is the closure of the union of the
  supports of the toric divisors `toricDivisor` over the rays $\rho$ of $\sigma$.

## Implementation notes

A closed subscheme of $X_\sigma$ is recorded by its quasi-coherent ideal sheaf, an element of
`AlgebraicGeometry.Scheme.IdealSheafData`. The reduced closed subscheme on a closed subset $Z$ has
ideal sheaf `AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`; the scheme
$\partial X_\sigma$ is the `AlgebraicGeometry.Scheme.IdealSheafData.subscheme` of `toricBoundary`,
and its closed immersion into $X_\sigma$ is the corresponding
`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`. The set of rays $\sigma(1)$ is the set of
cones $\rho$ satisfying `PointedCone.IsRayOf`, and the underlying set of $D_\rho$ is the support of
its ideal sheaf.

The definition is stated for an arbitrary commutative coefficient ring $k$ and an arbitrary pointed
cone $\sigma \subseteq A \otimes_R N$; the toric boundary of a cone $\sigma \subseteq N_\mathbb{R}$
is the case $k = \mathbb{C}$, $A = \mathbb{R}$, $R = \mathbb{Z}$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2, §8.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The *toric boundary* $\partial X_\sigma$ of the affine toric variety $X_\sigma$ of a pointed
cone $\sigma \subseteq A \otimes_R N$, as the ideal sheaf of the reduced closed subscheme of
$X_\sigma$ whose underlying set is the closure of the union of the toric divisors $D_\rho$
(`toricDivisor`) over the rays $\rho$ of $\sigma$. -/
@[mmp "def_tsr_toric_boundary"]
public noncomputable def toricBoundary (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ : _root_.PointedCone A (A ⊗[R] N)) :
    (affineToricVariety k A p (σ : Set (A ⊗[R] N))).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨closure (⋃ (ρ : _root_.PointedCone A (A ⊗[R] N)) (_ : PointedCone.IsRayOf p ρ σ),
        ((toricDivisor k A p (σ : Set (A ⊗[R] N)) (ρ : Set (A ⊗[R] N))).support :
          Set (affineToricVariety k A p (σ : Set (A ⊗[R] N))))),
      isClosed_closure⟩

end MMP

end
