module
public import Mathlib.Algebra.MonoidAlgebra.Degree
public import Mathlib.RingTheory.Localization.FractionRing
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.Ray

/-!
# The monomial valuation of a lattice point

Let `N` be a lattice, that is a free abelian group of finite rank, let `M = Hom_ℤ(N, ℤ)` be the
dual lattice, write `⟨m, n⟩ ∈ ℤ` for the evaluation of `m ∈ M` at `n ∈ N`, and fix `u ∈ N`. Every
element of the group algebra `ℂ[M]` is a finite sum `f = ∑ c_m χ^m` with `c_m ∈ ℂ`, where `χ^m` is
the basis element of `ℂ[M]` indexed by `m ∈ M`. For `f ≠ 0` the monomial valuation of `u` is
`v_u(f) = min {⟨m, u⟩ | c_m ≠ 0}`. A nonzero element `φ` of the fraction field `ℂ(M)` of `ℂ[M]` is
a quotient `φ = f / g` with `f, g ∈ ℂ[M] ∖ {0}`, and `v_u(φ) = v_u(f) - v_u(g)`. The valuation ring
of `v_u` is `𝒪_{v_u} = {0} ∪ {φ ∈ ℂ(M) ∖ {0} | v_u(φ) ≥ 0}`. Let `σ` be a rational polyhedral cone
in `N_ℝ = N ⊗_ℤ ℝ`, let `ρ` be a ray of `σ`, that is a one-dimensional face, and let `u_ρ ∈ N` be
the primitive generator of `ρ`, the generator of the monoid `ρ ∩ N`. The monomial valuation of
`u_ρ` is written `v_ρ = v_{u_ρ}`.

## Main definitions

* `monomialValuation R p u`: for a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, a point `u : N` and a
  fraction field `K` of the monoid algebra `R[M]`, the function `K → WithTop ℤ` sending
  `φ = f / g` to `v_u(f) - v_u(g)`.

## Implementation notes

The coefficients lie in an arbitrary commutative ring `R` rather than in `ℂ`. The duality between
`N` and `M` is a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, with `p m u = ⟨m, u⟩`.

For `f ∈ R[M]`, `v_u(f)` is `AddMonoidAlgebra.infDegree` for the degree function
`m ↦ (p m u : WithTop ℤ)`: the minimum of `p m u` over the support of `f`, and `⊤` for `f = 0`.

For `φ` in a fraction field `K` of `R[M]`, the representation `φ = f / g` is given by
`IsLocalization.sec`, with `g` a nonzero divisor of `R[M]`. Values lie in `WithTop ℤ`, where
`⊤ - a = ⊤`. Hence `monomialValuation R p u 0 = ⊤`, as for an additive valuation, and
`𝒪_{v_u} = {φ | 0 ≤ monomialValuation R p u φ}`. Nonzero `φ` have finite values when `R[M]` is a
domain.

For a ray `ρ` of `σ`, that is `PointedCone.IsRayOf p ρ σ`, with primitive generator `u_ρ : N`, the
valuation `v_ρ` is `monomialValuation R p u_ρ`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §3.3 and §4.1
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §3.3
-/

@[expose] public section

namespace MMP

variable (R : Type*) {M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]

/-- The monomial valuation `v_u` of a point `u : N` on a fraction field `K` of the monoid algebra
`R[M]`, for a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. For `f ∈ R[M]`, `v_u(f)` is the minimum of `p m u`
over the support of `f` (`AddMonoidAlgebra.infDegree`). The value of `v_u` at a fraction
`φ = f / g` is `v_u(f) - v_u(g)`, where `(f, g)` is the representation `IsLocalization.sec` of `φ`.
The value at `0` is `⊤`. -/
@[mmp "def_tsr_monomial_valuation"]
public noncomputable def monomialValuation (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [CommRing K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K]
    (φ : K) : WithTop ℤ :=
  (IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ).1.infDegree
      (fun m => ((p m u : ℤ) : WithTop ℤ)) -
    ((IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ).2 :
      AddMonoidAlgebra R M).infDegree (fun m => ((p m u : ℤ) : WithTop ℤ))

end MMP

end
