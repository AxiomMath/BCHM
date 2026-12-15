module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Affine toric varieties

Let $N$ be a lattice with dual lattice $M$, and let $σ ⊆ N_ℝ$ be a cone. The *affine toric
variety* of $σ$ is $X_σ = \operatorname{Spec} ℂ[P_σ]$, the spectrum of the semigroup algebra of
the monoid $P_σ = σ^∨ ∩ M$ of lattice points of the dual cone. Since $\{0\}^∨ = M_ℝ$, we have
$P_{\{0\}} = M$, and the *torus* is $T_N = X_{\{0\}} = \operatorname{Spec} ℂ[M]$. The inclusion
$ℂ[P_σ] ⊆ ℂ[M]$ induces a morphism $ι_σ : T_N → X_σ$.

## Main definitions

* `affineToricVariety`: for a pairing `p : M →ₗ[R] N →ₗ[R] R` and a subset `σ : Set (A ⊗[R] N)`,
  the affine scheme $\operatorname{Spec} k[P_σ]$, where $P_σ$ is `toricMonoid A p σ` and
  $k[P_σ] ⊆ k[M]$ is its `supportedSubalgebra`.

## Implementation notes

The definition is stated for an arbitrary commutative coefficient ring `k` and an arbitrary
subset `σ`; the affine toric variety of a cone $σ ⊆ N_ℝ$ is the case `k = ℂ`, `A = ℝ`, `R = ℤ`,
`p` the evaluation pairing, and `σ` a salient rational polyhedral cone
(`PointedCone.IsRationalPolyhedral`). Neither hypothesis on `σ` is needed to form the scheme.

The torus $T_N = \operatorname{Spec} ℂ[M]$ is `Spec (CommRingCat.of (AddMonoidAlgebra ℂ M))`,
and $ι_σ : T_N → X_σ$ is `Spec.map` of the inclusion `Subalgebra.val` of $ℂ[P_σ]$ into $ℂ[M]$.
The scheme $X_{\{0\}}$ is the spectrum of the subalgebra $ℂ[P_{\{0\}}] = ⊤$ of $ℂ[M]$, which is
isomorphic, but not equal, to $ℂ[M]$; so $T_N$ is written directly as $\operatorname{Spec} ℂ[M]$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The affine toric variety $X_σ = \operatorname{Spec} k[P_σ]$ of a subset `σ : Set (A ⊗[R] N)`:
the spectrum of the subalgebra $k[P_σ] ⊆ k[M]$ spanned by the characters of `toricMonoid A p σ`,
the monoid $P_σ$ of lattice points of the dual cone $σ^∨$. For a cone $σ ⊆ N_ℝ$ (with `k = ℂ`,
`A = ℝ`) this is the affine toric variety of $σ$. -/
@[mmp "def_tsr_affine_toric_variety"]
public noncomputable abbrev affineToricVariety (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A]
    (p : M →ₗ[R] N →ₗ[R] R) (σ : Set (A ⊗[R] N)) : Scheme :=
  Spec (.of (supportedSubalgebra k (toricMonoid A p σ)))

end MMP

end
