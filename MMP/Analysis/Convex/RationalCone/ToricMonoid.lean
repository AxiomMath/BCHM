module
public import MMP.Analysis.Convex.RationalCone.DualCone

/-!
# The monoid of lattice points of a dual cone

Let `p : M →ₗ[R] N →ₗ[R] R` be an `R`-bilinear pairing, let `A` be an ordered `R`-algebra and let
`σ ⊆ A ⊗[R] N` be a subset. The elements `m ∈ M` with
`1 ⊗ₜ m ∈ dualConeBaseChange A (LinearMap.flip p) σ` form an additive submonoid `toricMonoid A p σ`
of `M`, since `dualConeBaseChange A (LinearMap.flip p) σ` is a pointed cone and `m ↦ 1 ⊗ₜ m` is
additive. For a lattice `N`, its dual lattice `M = Module.Dual ℤ N`, the evaluation pairing
`p = LinearMap.id` and `A = ℝ`, `toricMonoid ℝ p σ` is the monoid `σ^∨ ∩ M` of lattice points of
the dual cone `σ^∨ ⊆ ℝ ⊗[ℤ] M` of `σ`; for a rational polyhedral cone `σ`, the semigroup algebra
`ℂ[σ^∨ ∩ M]` is the coordinate ring of the affine toric variety `U_σ`.

## Main definitions

* `toricMonoid`: `toricMonoid A p σ` is the additive submonoid of all `m ∈ M` with
  `1 ⊗ₜ m ∈ dualConeBaseChange A (LinearMap.flip p) σ`.

## Implementation notes

`toricMonoid A p σ` is the preimage of `dualConeBaseChange A (LinearMap.flip p) σ` under
`TensorProduct.mk R A M 1 : M →ₗ[R] A ⊗[R] M`, the map `m ↦ 1 ⊗ₜ m`. `toricMonoid` is an
abbreviation for an `AddSubmonoid.comap`, so membership unfolds by `AddSubmonoid.mem_comap` and
`PointedCone.mem_dual`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, American Mathematical Society, 2011,
  §1.2
* W. Fulton, *Introduction to Toric Varieties*, Princeton University Press, 1993, §1.3
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Given an `R`-bilinear pairing `p : M →ₗ[R] N →ₗ[R] R`, an ordered `R`-algebra `A` and a subset
`σ ⊆ A ⊗[R] N`, `toricMonoid A p σ` is the additive submonoid of all `m ∈ M` with
`1 ⊗ₜ m ∈ dualConeBaseChange A (LinearMap.flip p) σ`, and `m ∈ toricMonoid A p σ` if and only if
`0 ≤ pairingBaseChange A (LinearMap.flip p) u (1 ⊗ₜ m)` for every `u ∈ σ`. -/
@[mmp "def_tsr_toric_monoid"]
public noncomputable abbrev toricMonoid (A : Type*) [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R) (σ : Set (A ⊗[R] N)) :
    AddSubmonoid M :=
  (dualConeBaseChange A p.flip σ).toAddSubmonoid.comap (TensorProduct.mk R A M 1).toAddMonoidHom

end MMP

end
