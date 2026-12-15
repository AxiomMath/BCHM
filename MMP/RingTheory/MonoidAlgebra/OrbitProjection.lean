module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.ToricMonoid

/-!
# The projection of a toric algebra onto a face

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a cone with monoid of lattice points
`P_σ = σ^∨ ∩ M`, and let `F` be a face of `σ`. The *projection onto `F`* is the `ℂ`-linear map
`π_F : ℂ[P_σ] → ℂ[M]` with `π_F(χ^p) = χ^p` for `p ∈ P_σ ∩ F^⊥` and `π_F(χ^p) = 0` for
`p ∈ P_σ \ F^⊥`. It keeps the terms of `f = ∑ c_p χ^p` whose exponent vanishes on `F` and discards
the others.

## Main definitions

* `orbitProjection`: for a pairing `p : M →ₗ[R] N →ₗ[R] R` and subsets `σ F ⊆ A ⊗[R] N`, the
  `k`-linear map `k[P_σ] → k[M]` sending `χ^m` to `χ^m` if `⟨m, u⟩ = 0` for all `u ∈ F`, and to `0`
  otherwise.

## Implementation notes

The map is defined for arbitrary subsets `σ` and `F`; the projection onto a face `F` of a cone `σ`
is the case `k = ℂ`, `A = ℝ`, `R = ℤ`. It is the restriction to the subalgebra `k[P_σ]` of `k[M]`
of the `k`-linear endomorphism of `k[M]` defined on the basis of characters `χ^m` by the same rule.
The pairing `⟨m, u⟩` of `m ∈ M` with `u ∈ A ⊗[R] N` is the base change of `p` to `A`, applied to
`1 ⊗ₜ m` and `u`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

open Classical in
/-- The `k`-linear map `π_F : k[P_σ] → k[M]`, where `P_σ` is the monoid of `m ∈ M` with
`0 ≤ ⟨m, u⟩` for all `u ∈ σ`, sending a character `χ^m`, `m ∈ P_σ`, to `χ^m` if `m ∈ F^⊥`, i.e.
if `⟨m, u⟩ = 0` for all `u ∈ F`, and to `0` otherwise. -/
@[mmp "def_tsr_orbit_projection"]
public noncomputable def orbitProjection (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ F : Set (A ⊗[R] N)) :
    supportedSubalgebra k (toricMonoid A p σ) →ₗ[k] AddMonoidAlgebra k M :=
  (AddMonoidAlgebra.basis M k).constr k
      (fun m => if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
        AddMonoidAlgebra.of' k M m else 0) ∘ₗ
    (supportedSubalgebra k (toricMonoid A p σ)).val.toLinearMap

end MMP

end
