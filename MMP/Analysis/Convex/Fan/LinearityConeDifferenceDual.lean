module
public import MMP.Analysis.Convex.RationalCone.DualCone
public import MMP.Analysis.Convex.Fan.OrderFunction

/-!
# Differences of lattice points are nonnegative on linearity cones

We work over a commutative semiring `R`, with `R`-modules `M` and `N`, `M` an additive group, a
pairing `p : M →ₗ[R] N →ₗ[R] R`, and a linearly ordered commutative `R`-algebra `𝕜`. We write
`⟨·, ·⟩` for the base change `pairingBaseChange 𝕜 p` of `p` to `𝕜`. For a pointed cone `σ` in
`𝕜 ⊗[R] N` and a finite subset `A` of `M` with `hA : A.Nonempty`, the order function
`orderFunction 𝕜 p A hA` sends `u` to the minimum of `⟨1 ⊗ₜ b, u⟩` over `b ∈ A`. The linearity cone
of `a : M` is the set of `u ∈ σ` at which `⟨1 ⊗ₜ a, u⟩` equals the order function. For every
`b ∈ A` and every `u` in the linearity cone of `a`, `⟨1 ⊗ₜ a, u⟩ ≤ ⟨1 ⊗ₜ b, u⟩`, so `1 ⊗ₜ (b - a)`
lies in the dual cone of the linearity cone of `a`.

## Main results

* `one_tmul_sub_mem_dualConeBaseChange_setOf_eq_orderFunction`: for `a : M` and `b ∈ A`, the
  element `1 ⊗ₜ (b - a)` of `𝕜 ⊗[R] M` lies in the dual cone of
  `{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = orderFunction 𝕜 p A hA u}`.

## Implementation notes

The linearity cone of `a` is written as its underlying set, matching `linearitySubdivision`, and
its dual cone in `𝕜 ⊗[R] M` is `dualConeBaseChange 𝕜 p.flip` applied to that set. The dual cone of
a set depends only on the set, so it agrees with the dual cone of the pointed cone with that
carrier.

No hypothesis that `σ` is rational polyhedral or that `a ∈ A` is needed: only `b ∈ A` is used,
through the inequality `orderFunction 𝕜 p A hA u ≤ ⟨1 ⊗ₜ b, u⟩`. The scalars `𝕜` form a linearly
ordered commutative ring, so that `⟨1 ⊗ₜ (b - a), u⟩ = ⟨1 ⊗ₜ b, u⟩ - ⟨1 ⊗ₜ a, u⟩`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R 𝕜 M N : Type*} [CommSemiring R] [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
  [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

private theorem pairingBaseChange_flip_apply_tmul (p : M →ₗ[R] N →ₗ[R] R) (m : M)
    (u : 𝕜 ⊗[R] N) :
    pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[R] m) = pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] m) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c n => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

/-- For a pairing `p : M →ₗ[R] N →ₗ[R] R`, a pointed cone `σ` in `𝕜 ⊗[R] N`, a finite subset `A`
of `M` with `hA : A.Nonempty`, `a : M` and `b ∈ A`, the element `1 ⊗ₜ (b - a)` of `𝕜 ⊗[R] M` lies
in the dual cone, for the pairing `pairingBaseChange 𝕜 p.flip`, of the set
`{u ∈ σ | pairingBaseChange 𝕜 p (1 ⊗ₜ a) u = orderFunction 𝕜 p A hA u}`. -/
@[mmp "lem_tsr_sub_linearity_difference_dual"]
public theorem one_tmul_sub_mem_dualConeBaseChange_setOf_eq_orderFunction
    (p : M →ₗ[R] N →ₗ[R] R) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (A : Finset M)
    (hA : A.Nonempty) (a : M) {b : M} (hb : b ∈ A) :
    (1 : 𝕜) ⊗ₜ[R] (b - a) ∈ dualConeBaseChange 𝕜 p.flip
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} := by
  rw [PointedCone.mem_dual]
  rintro u ⟨-, hu⟩
  rw [pairingBaseChange_flip_apply_tmul, TensorProduct.tmul_sub, map_sub, LinearMap.sub_apply,
    sub_nonneg, hu]
  exact Finset.inf'_le _ hb

end MMP

end
