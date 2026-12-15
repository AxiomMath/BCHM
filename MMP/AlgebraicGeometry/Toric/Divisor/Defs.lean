module
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Toric divisors of an affine toric variety

Let $N$ be a lattice with dual lattice $M$, let $σ ⊆ N_ℝ$ be a cone with affine toric variety
$X_σ = \operatorname{Spec} ℂ[P_σ]$, and let $ρ ∈ σ(1)$ be a ray of $σ$. The *toric divisor* $D_ρ$
is the reduced closed subscheme of $X_σ$ whose underlying set is the zero locus
$V(𝔭_{σ,ρ}) = \{𝔮 ∈ \operatorname{Spec} ℂ[P_σ] \mid 𝔭_{σ,ρ} ⊆ 𝔮\}$ of the orbit ideal $𝔭_{σ,ρ}$.
For $m ∈ P_σ$ one has $m ∉ ρ^⊥$ if and only if $⟨m, v_ρ⟩ > 0$, since $ρ = ℝ_{≥0} v_ρ$.

## Main definitions

* `toricDivisor`: the ideal sheaf on `affineToricVariety k A p σ` of the reduced closed subscheme
  whose underlying set is the zero locus of `orbitIdeal k A p σ ρ`.

## Implementation notes

A closed subscheme of $X_σ$ is recorded by its quasi-coherent ideal sheaf, an element of
`AlgebraicGeometry.Scheme.IdealSheafData`; the reduced closed subscheme on a closed subset $Z$ is
the subscheme of the vanishing ideal sheaf `AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`
of $Z$. Accordingly $D_ρ$ is the ideal sheaf `toricDivisor k A p σ ρ`, the scheme $D_ρ$ is its
`AlgebraicGeometry.Scheme.IdealSheafData.subscheme`, and the closed immersion $D_ρ → X_σ$ is its
`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`. Prime divisors are recorded in the same form,
so $D_ρ$ is compared with prime divisors through their ideal sheaves.

The definition is stated for an arbitrary commutative coefficient ring `k` and arbitrary subsets
`σ ρ : Set (A ⊗[R] N)`; the toric divisor of a ray $ρ$ of a cone $σ ⊆ N_ℝ$ is the case $k = ℂ$,
$A = ℝ$, $R = ℤ$ with $ρ$ a ray of $σ$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The *toric divisor* $D_ρ$ of `ρ : Set (A ⊗[R] N)` on the affine toric variety
`affineToricVariety k A p σ`, as the ideal sheaf of the reduced closed subscheme whose underlying
set is the zero locus of the orbit ideal `orbitIdeal k A p σ ρ`. The scheme $D_ρ$ is
`(toricDivisor k A p σ ρ).subscheme`. -/
@[mmp "def_tsr_toric_divisor"]
public noncomputable def toricDivisor (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ ρ : Set (A ⊗[R] N)) : (affineToricVariety k A p σ).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨PrimeSpectrum.zeroLocus
        (orbitIdeal k A p σ ρ : Set (supportedSubalgebra k (toricMonoid A p σ))),
      PrimeSpectrum.isClosed_zeroLocus _⟩

end MMP

end
