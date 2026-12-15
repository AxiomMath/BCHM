module
public import Mathlib.LinearAlgebra.Dual.Defs
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing

/-!
# The boundary monomial exponent of a homomorphism to `ℤ^k`

Let $N$ be a free abelian group of finite rank, with dual
$M = \operatorname{Hom}_{\mathbb{Z}}(N, \mathbb{Z})$, and let $\varphi : N \to \mathbb{Z}^k$ be a
homomorphism. Write $e_1^*, \dots, e_k^*$ for the coordinate functionals of $\mathbb{Z}^k$, and
$\varphi^* : \operatorname{Hom}_{\mathbb{Z}}(\mathbb{Z}^k, \mathbb{Z}) \to M$,
$\lambda \mapsto \lambda \circ \varphi$, for the dual map of $\varphi$. The *boundary monomial
exponent* of $\varphi$ is $\psi_\varphi = \varphi^*(e_1^* + \dots + e_k^*) \in M$, the functional
$v \mapsto \sum_j \varphi(v)_j$ on $N$. In the group algebra $\mathbb{C}[M]$, with $\chi^m$ the
basis element indexed by $m \in M$, the monomial $\chi^{\psi_\varphi}$ is the product
$\prod_j \chi^{e_j^* \circ \varphi}$. When $\varphi$ is an isomorphism, the
$\chi^{e_j^* \circ \varphi}$ are the coordinates $x_1, \dots, x_k$ of the affine toric variety
$\mathbb{C}^k$ of the cone $\varphi^{-1}(\mathbb{Z}_{\ge 0}^k)$, and
$\chi^{\psi_\varphi} = x_1 \cdots x_k$ vanishes exactly on the toric boundary of $\mathbb{C}^k$,
which is the union of the coordinate hyperplanes $\{x_j = 0\}$.

## Main definitions

* `boundaryMonomialExponent`: the functional $\varphi^*(e_1^* + \dots + e_k^*)$ on `N`, for a
  linear map `φ : N →ₗ[R] ι → R` with `ι` finite.

## Implementation notes

`boundaryMonomialExponent` is defined for any commutative semiring `R` and any `R`-module `N`; a
homomorphism $\varphi : N \to \mathbb{Z}^k$ is obtained with `R = ℤ` and `ι = Fin k`. The dual $M$
is `Module.Dual R N`, the dual map $\varphi^*$ is `LinearMap.dualMap`, and the coordinate
functional $e_j^*$ is `LinearMap.proj j`. The group algebra $\mathbb{C}[M]$ is
`AddMonoidAlgebra ℂ (Module.Dual ℤ N)`, in which $\chi^m$ is `AddMonoidAlgebra.of' ℂ _ m`.
`boundaryMonomialExponent` is an abbreviation, and `simp` evaluates `boundaryMonomialExponent φ v`
to `∑ j, φ v j`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2, §1.3
-/

@[expose] public section

namespace MMP

variable {R N ι : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N] [Fintype ι]

/-- The pullback `ψ_φ = φ^*(∑ j, e_j*)` of the sum of the coordinate functionals `e_j*` of `R^ι`
along a linear map `φ : N → R^ι`: the functional `v ↦ ∑ j, φ v j` on `N`. -/
@[mmp "def_tsr_ws_boundary_monomial"]
public noncomputable abbrev boundaryMonomialExponent (φ : N →ₗ[R] ι → R) : Module.Dual R N :=
  φ.dualMap (∑ i, LinearMap.proj i)

end MMP

end
